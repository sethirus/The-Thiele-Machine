// Independent search for the two missing first-visit floors. See README.
// The ordinary Coq heap is numbered from zero. Each side has 63 places.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Word = uint64_t;
using Edge = pair<int, int>;
constexpr int inf = 1000, top = 5, places = 63;
struct Card {
    int load = 0, root = 0;
    vector<int> edges;
};
struct Grid {
    vector<vector<Edge>> rows;
    int get(int i, int j) const {
        if (!i || !j || i >= int(rows.size())) return 0;
        auto &r = rows[i];
        auto p = lower_bound(r.begin(), r.end(), Edge(j, 0));
        return p == r.end() || p->first != j ? 0 : p->second;
    }
};

int stock, target;
Grid grid[top+1][2];
vector<Card> cards;

int number() {
    uint32_t v;
    if (!cin.read(reinterpret_cast<char*>(&v), sizeof(v)) || v > 20000000)
        throw runtime_error("bad card stream");
    return int(v);
}

void read_cards() {
    for (int h = 1; h <= top; ++h) {
        for (int k = number(); k; --k) {
            int b = number(), i = number(), j = number(), node = number();
            if (b > 1 || !i || !j || !node) throw runtime_error("bad child");
            auto &rows = grid[h][b].rows;
            if (i >= int(rows.size())) rows.resize(i+1);
            rows[i].emplace_back(j, node);
        }
        for (auto &g : grid[h]) for (auto &r : g.rows) sort(r.begin(), r.end());
    }
    int n = number();
    if (n != (stock == 11 ? 66543 : 111788)) throw runtime_error("wrong graph");
    cards.resize(n+1);
    for (int k = 0; k < n; ++k) {
        auto &c = cards.at(number());
        c.load = number();
        c.root = number();
        for (int e = number(); e; --e) c.edges.push_back(number());
    }
    if (cin.peek() != EOF || cards[1].load) throw runtime_error("wrong format");
    for (int i = 1; i <= n; ++i) {
        auto &c = cards[i];
        if (c.load > stock || c.root > 1 || c.edges.empty()) throw runtime_error("bad card");
        for (int j : c.edges)
            if (!j || abs(cards.at(j).load - c.load) != 1) throw runtime_error("bad edge");
    }
}

// Reconstruct loads, root bits and all required outgoing edges at
// every height, starting from the two leaves. No distance labels
// or choices of colours by the generator enter this test.
void check_grids() {
    vector<Card> prev{{}, {0,0,{2}}, {1,1,{1}}};
    for (int h=1; h<=top; ++h) {
        if (grid[h][0].get(1,1)!=1) throw runtime_error("missing empty board");
        vector<Card> here(1);
        vector<unordered_set<int>> arcs(1);
        for (int b=0; b<=1; ++b) {
            const auto &g=grid[h][b];
            for (int i=1; i<int(g.rows.size()); ++i) {
                int last=0;
                for (auto [j,label]:g.rows[i]) {
                    if (j<=last || g.get(j,i)!=label)
                        throw runtime_error("duplicate or asymmetric child pair");
                    last=j;
                    auto &left=prev.at(i);
                    auto &right=prev.at(j);
                    int count=b+left.load+right.load;
                    if (!label || count>stock) throw runtime_error("invalid child pair");
                    if (label>=int(here.size())) {
                        here.resize(label+1,Card{-1,0,{}});
                        arcs.resize(label+1);
                    }
                    auto &row=here[label];
                    if (row.load<0) row=Card{count,b,{}};
                    if (row.load!=count || row.root!=b)
                        throw runtime_error("inconsistent load or root");
                    auto require=[&](int dest) {
                        if (!dest) throw runtime_error("missing grid successor");
                        arcs[label].insert(dest);
                    };
                    if (left.root && right.root && count+1-2*b<=stock)
                        require(grid[h][1-b].get(i,j));
                    for (int x:left.edges)
                        if (count-left.load+prev.at(x).load<=stock) require(g.get(x,j));
                    for (int y:right.edges)
                        if (count-right.load+prev.at(y).load<=stock) require(g.get(i,y));
                }
            }
        }
        for (size_t i=1; i<here.size(); ++i) {
            auto &c=here[i];
            if (c.load<0) throw runtime_error("unused card label");
            c.edges.assign(arcs[i].begin(),arcs[i].end());
            sort(c.edges.begin(),c.edges.end());
        }
        prev=move(here);
    }
    if (cards.size()!=prev.size()) throw runtime_error("wrong card count");
    for (size_t i=1; i<cards.size(); ++i) {
        auto &c=cards[i];
        if (c.load!=prev[i].load || c.root!=prev[i].root || c.edges!=prev[i].edges)
            throw runtime_error("final card graph mismatch");
    }
}

// Four bits per high, first high in the low digit. A zero ends the word.
int high(Word p, int i) { return (p >> (4*(i-1))) & 15; }
int length(Word p) {
    int n = 0;
    for (; p; p >>= 4) ++n;
    return n;
}
Word step(Word p, int n) {
    if (p >> (4*n)) return p & ((Word(1) << (4*n))-1);
    Word q = 0;
    for (int i = n; i; --i) q = q*16 + max(n, high(p,i));
    return q;
}
bool below(Word p, Word q) {
    for (; p; p >>= 4, q >>= 4) if ((p&15) > (q&15)) return false;
    return true;
}
Word allowance(Word p, int count) {
    Word q = 0;
    for (int j = count; j; --j) {
        int cap = stock;
        for (int i = 1; high(p,i)+j > stock; ++i) cap = stock-i;
        q = q*16 + cap;
    }
    return q;
}

using Offer = pair<int, Word>;
// Replay the local conditions of Drawer.check on unpacked entries.
// Do not use the search's step(), below(), length() or queue order here.
struct Ticket {
    int time;
    array<uint8_t,12> highs{};
};

Ticket unpack(int t, Word p) {
    Ticket a{t};
    for (auto &h : a.highs) {
        h = p % 16;
        p /= 16;
    }
    if (p) throw runtime_error("ticket exceeds twelve places");
    return a;
}

bool covers(const vector<Ticket> &row, const Ticket &need) {
    for (const auto &a : row) {
        if (a.time > need.time) continue;
        size_t i = 0;
        while (i < a.highs.size() && a.highs[i] <= need.highs[i]) ++i;
        if (i == a.highs.size()) return true;
    }
    return false;
}

using Drawer = vector<vector<Ticket>>;
void verify_drawer(const Drawer &rows, const vector<Offer> &offers, int limit) {
    if (stock < 3 || stock > 12 || rows.size() != cards.size() ||
        cards.at(1).load || !covers(rows.at(1), Ticket{0}))
        throw runtime_error("bad starting ticket");
    vector<Ticket> quotes;
    for (auto [t,p] : offers) quotes.push_back(unpack(t,p));
    uint64_t tickets = 0, edges = 0, finishes = 0;
    for (size_t i = 1; i < cards.size(); ++i) {
        const auto &c = cards[i];
        for (const auto &a : rows[i]) {
            ++tickets;
            if (a.time < 0 || a.time > limit || c.load < 0 || c.load > stock)
                throw runtime_error("bad time or stock");
            for (int k = 0; k < 12; ++k) {
                int h = a.highs[k];
                if (k < c.load ? (h < c.load || h > stock) : h != 0)
                    throw runtime_error("bad count on ticket");
            }
            if (c.root && c.load <= stock-2) {
                ++finishes;
                if (!covers(quotes,a)) throw runtime_error("missing offer");
            }
            if (a.time == limit) continue;
            for (int j : c.edges) {
                ++edges;
                int n = cards.at(j).load;
                if (j == 0 || n < 0 || n > stock) throw runtime_error("bad destination");
                Ticket b{a.time+1};
                for (int k = 0; k < n; ++k)
                    b.highs[k] = max(n, int(a.highs[k]));
                if (!covers(rows[j],b)) throw runtime_error("uncovered arrow");
            }
        }
    }
    cout << tickets << " tickets, " << edges << " arrows, " << finishes
         << " finishes covered on the supplied graph." << endl;
}

template<class Save>
vector<Offer> frontier(int limit, Save save) {
    vector<vector<Word>> seen(cards.size());
    vector<Offer> now{{1,0}}, next, out;
    for (int t = 0; !now.empty() && t <= limit; ++t) {
        next.clear();
        for (auto [i,p] : now) {
            save(i,t,p);
            auto &c = cards[i];
            if (c.root && c.load <= stock-2 &&
                none_of(out.begin(),out.end(),[p](Offer x){return below(x.second,p);}))
                out.emplace_back(t,p);
            if (t == limit) continue;
            for (int j : c.edges) {
                int n = cards[j].load;
                if (!n) continue;  // The empty start already costs zero.
                Word q = step(p,n);
                auto &v = seen[j];
                if (any_of(v.begin(),v.end(),[q](Word r){return below(r,q);})) continue;
                v.push_back(q);
                next.emplace_back(j,q);
            }
        }
        swap(now,next);
    }
    return out;
}

// Packed subtree: root bit, small child, large child (two fixed widths).
// Generate all child-swap classes with the given number of occupied places.
map<Edge,vector<Word>> shapes;
const vector<Word>& generate(int h, int n) {
    Edge key{h,n};
    auto it = shapes.find(key);
    if (it != shapes.end()) return it->second;
    auto &out = shapes[key];
    if (!h) {
        if (n <= 1) out.push_back(n);
    } else for (int b = (h == top); b <= 1; ++b) {
        for (int i = 0; 2*i <= n-b; ++i) {
            int j = n-b-i;
            for (Word x : generate(h-1,i)) for (Word y : generate(h-1,j))
                if (i != j || x <= y) out.push_back((x << (1<<h)) | (y<<1) | b);
        }
    }
    return out;
}
Word expand(Word code, int h = top, int v = 0) {
    if (!code) return 0;
    Word b = (code&1) << v;
    if (h) {
        int shift = 1 << h;
        b |= expand(code >> shift,h-1,2*v+1);
        b |= expand((code >> 1)&((Word(1)<<(shift-1))-1),h-1,2*v+2);
    }
    return b;
}

// Count unordered pairs independently by their generating polynomial.
// For f(x) counting child shapes, the diagonal pairs need the extra f(x²)
// term before dividing by two. At the top the root must be occupied.
Word shape_count(int n) {
    vector<Word> f(n+1);
    f[0]=f[1]=1;
    for (int h=1; h<=top; ++h) {
        vector<Word> next(n+1);
        for (int t=0; t<=n; ++t) {
            Word twice=t%2 ? 0 : f[t/2];
            for (int i=0; i<=t; ++i) twice+=f[i]*f[t-i];
            if (h!=top) next[t]+=twice/2;
            if (t<n) next[t+1]+=twice/2;
        }
        f.swap(next);
    }
    return f[n];
}
Word canonical(Word key,int h) {
    if (!h || !key) return key;
    int shift=1<<h;
    Word left=canonical(key>>shift,h-1);
    Word right=canonical((key>>1)&((Word(1)<<(shift-1))-1),h-1);
    return (min(left,right)<<shift) | (max(left,right)<<1) | (key&1);
}
void check_finishes() {
    for (int n=1; n<=stock-2; ++n) {
        vector<Word> keys;
        for (Word sh:generate(top,n)) {
            if (!(sh&1) || (sh>>places) || __builtin_popcountll(sh)!=n)
                throw runtime_error("invalid finishing board");
            keys.push_back(canonical(sh,top));
        }
        sort(keys.begin(),keys.end());
        if (keys.size()!=shape_count(n) || adjacent_find(keys.begin(),keys.end())!=keys.end())
            throw runtime_error("incomplete finishing classes");
    }
}
bool full_supply=false;
uint64_t absent=0, proofs=0, raised=0, predecessors=0;

struct Reverse {
    vector<int> caps, level;
    vector<vector<int>> distance;
    vector<unordered_map<Word,int>> visited;
    array<int,places> label{};
    array<Word,places> code{};

    // At a drop from cap i to cap i+1, change stages while at most i
    // pennies are down. Stage changes cost zero, physical moves cost one.
    explicit Reverse(Word p) {
        for (int i=1; p; ++i,p>>=4) {
            int n = p&15;
            if (caps.empty() || caps.back()!=n) {
                caps.push_back(n);
                level.push_back(i-1);
            }
        }
        visited.resize(caps.size());
        distance.assign(caps.size(),vector<int>(cards.size(),inf));
        deque<Edge> q{{0,1}};
        distance[0][1]=0;
        while (!q.empty()) {
            auto [a,i]=q.front();
            q.pop_front();
            int d=distance[a][i];
            if (a+1<int(caps.size()) && cards[i].load<=level[a+1] && distance[a+1][i]>d) {
                distance[a+1][i]=d;
                q.emplace_front(a+1,i);
            }
            for (int j : cards[i].edges)
                if (cards[j].load<=caps[a] && distance[a][j]>d+1) {
                    distance[a][j]=d+1;
                    q.emplace_back(a,j);
                }
        }
        check_distances();
    }

    // A lower bound does not require proving optimality of the deque
    // traversal. Check every arc, including changes at the same card.
    // Stage a here has caps.size()-1-a changes left in Distances.v.
    void check_distances() const {
        if (caps.empty() || cards.at(1).load || distance.at(0).at(1))
            throw runtime_error("bad distance at start");
        for (int a=0; a<int(caps.size()); ++a) {
            if (a && (level[a-1]>level[a] || level[a]>caps[a] || caps[a]>caps[a-1]))
                throw runtime_error("bad supply schedule");
            for (int i=1; i<int(cards.size()); ++i) {
                int d=distance[a][i];
                if (d<0 || d>inf) throw runtime_error("bad move price");
                if (a+1<int(caps.size()) && cards[i].load<=level[a+1] && distance[a+1][i]>d)
                    throw runtime_error("charged a free supply change");
                for (int j:cards[i].edges)
                    if (cards[j].load<=caps[a] && distance[a][j]>d+1)
                        throw runtime_error("overpriced card move");
            }
        }
    }
    void refresh(Word board,int x) {
        int h=top;
        for (int k=x+1; k>1; k/=2) --h;
        int b=(board>>x)&1;
        if (!h) {
            label[x]=b+1;
            code[x]=b;
        } else {
            int l=2*x+1, r=l+1;
            label[x]=grid[h][b].get(label[l],label[r]);
            Word u=code[l], v=code[r];
            code[x]=(min(u,v)<<(1<<h)) | (max(u,v)<<1) | b;
        }
    }
    void update(Word board,int x) {
        for (;;) {
            refresh(board,x);
            if (!x) return;
            x=(x-1)/2;
        }
    }
    bool can_return(Word board,int a,int d) {
        if (distance[a].at(label[0])>d) return false;
        if (!board) return true;
        int &old=visited[a][code[0]];
        if (old>=d) return false;
        old=d;
        if (a && cards[label[0]].load<=level[a] && can_return(board,a-1,d)) return true;
        for (int x=0; x<places; ++x) {
            if (x<31 && ((board>>(2*x+1))&3)!=3) continue;
            if (cards[label[0]].load==caps[a] && !((board>>x)&1)) continue;
            bool duplicate=false;
            for (int z=x; z; z=(z-1)/2)
                if (!(z&1) && code[z]==code[z-1]) {duplicate=true; break;}
            if (duplicate) continue;
            Word next=board^(Word(1)<<x);
            update(next,x);
            if (can_return(next,a,d-1)) return true;
            update(board,x);
        }
        return false;
    }
    // Check the final sparse bound, independently of the order in which
    // can_return filled it. At key (stage,board), visited stores a rejected
    // budget. Its claim is one larger. Missing entries claim nothing.
    int lower(int a) const {
        int d=distance.at(a).at(label[0]);
        auto it=visited[a].find(code[0]);
        return it==visited[a].end() ? d : max(d,it->second+1);
    }
    bool reset_board(Word board,bool finish=false) {
        for (int x=places-1; x>=0; --x) refresh(board,x);
        // Finish enumeration includes shapes with no address. A separate
        // reachability proof is required to rule them out. Never allow
        // an unaddressed entry inside the sparse predecessor check.
        if (full_supply && finish && !label[0]) { ++absent; return false; }
        if (!label[0] || cards.at(label[0]).load!=__builtin_popcountll(board))
            throw runtime_error("board disagrees with card");
        return true;
    }
    void check_sparse() {
        reset_board(0);
        if (lower(0)) throw runtime_error("positive price for empty board");
        for (int a=0; a<int(caps.size()); ++a) {
            for (auto [key,budget]:visited[a]) {
                ++raised;
                Word board=expand(key);
                reset_board(board);
                if (key!=code[0] || cards[label[0]].load>caps[a] || budget<0 || budget>=inf)
                    throw runtime_error("invalid raised board");
                if (a && cards[label[0]].load<=level[a] && lower(a-1)<=budget)
                    throw runtime_error("missing incoming supply change");
                // Both children are checked even when the search pruned one.
                // Generate the legal reversals directly from the heap bits.
                int count=__builtin_popcountll(board);
                for (int x=0; x<places; ++x) {
                    if (x<31 && ((board>>(2*x+1))&3)!=3) continue;
                    if (count==caps[a] && !((board>>x)&1)) continue;
                    ++predecessors;
                    update(board^(Word(1)<<x),x);
                    if (!label[0] || lower(a)<budget)
                        throw runtime_error("missing incoming board move");
                    update(board,x);
                }
            }
        }
    }
    void certify(int n,int bound) {
        // A successful search can leave partially explored cache entries.
        // Ask just the strict exclusion, with no two-at-a-time parity shortcut.
        for (auto &layer:visited) layer.clear();
        int last=int(caps.size())-1;
        for (Word sh:generate(top,n)) {
            Word board=expand(sh);
            if (!reset_board(board,true)) continue;
            if (can_return(board,last,bound-1))
                throw runtime_error("shorter route in lower-bound replay");
        }
        check_sparse();
        ++proofs;
        for (Word sh:generate(top,n)) {
            if (!reset_board(expand(sh),true)) continue;
            if (lower(last)<bound) throw runtime_error("uncovered finish");
        }
    }
    int price(int n,int ceiling) {
        int first=inf;
        for (int i=1; i<int(cards.size()); ++i)
            if (cards[i].load==n && cards[i].root) first=min(first,distance.back()[i]);
        for (int d=first; d<ceiling; d+=2) for (auto sh:generate(top,n)) {
            Word board=expand(sh);
            for (int x=places-1; x>=0; --x) refresh(board,x);
            if (can_return(board,int(caps.size())-1,d)) {
                if (d>first) certify(n,d);
                return d;
            }
        }
        if (ceiling>first) certify(n,ceiling);
        return max(first,ceiling);
    }
};

// The cached number is always a lower bound. Budget the most that
// side could spend even with the other side taking its cheapest offer.
struct Bound {
    int price = 0;
    bool attained = false;
};
map<Word,Bound> prices;
int checked_price(Word p,int ceiling) {
    auto &b = prices[p];
    if (!b.attained && b.price < ceiling) {
        b.price = Reverse(p).price(length(p),ceiling);
        b.attained = b.price < ceiling;
    }
    return b.price;
}

int splits=0;
bool exclude(Word p,Word q,int t,int u) {
    t=max(t,checked_price(p,target-1-u));
    if (t+u+1>=target) return true;
    u=max(u,checked_price(q,target-1-t));
    if (t+u+1>=target) return true;
    for (int i=1; i<=length(p); ++i) for (int j=1; j<=length(q); ++j)
        if (high(p,i)+j>stock && high(q,j)+i>stock) {
            auto reduce=[](Word w,int start,int cap) {
                Word v=0;
                for (int k=length(w); k; --k)
                    v=16*v+(k<start ? high(w,k) : min(high(w,k),cap));
                return v;
            };
            ++splits;
            return exclude(reduce(p,i,stock-j),q,t,u)
                && exclude(p,reduce(q,j,stock-i),t,u);
        }
    cout<<"Unexcluded pair "<<hex<<p<<" "<<q<<dec<<" at "<<t<<" + "<<u<<" + 1\n";
    return false;
}
} // namespace

bool check_bound(const vector<Offer> &offers) {
    prices.clear();
    splits=0;
    int pairs=0, cases=0;
    for (auto [t,p]:offers) for (auto [u,q]:offers) {
        if (t>u || t+u+1>=target || length(p)+length(q)>=stock ||
            !below(p,allowance(q,length(p)))) continue;
        ++pairs;
        // A cheaper offer may leave fewer pennies. Try every possible
        // actual count, even when neither offer itself has that count.
        for (int n=length(p); n+length(q)<stock; ++n)
            for (int m=length(q); n+m<stock; ++m) {
                ++cases;
                if (!exclude(allowance(q,n),allowance(p,m),t,u)) return false;
            }
    }
    if (!pairs || !cases) throw runtime_error("empty comparison");
    cout<<pairs<<" pairs, "<<cases<<" count choices, "<<prices.size()
        <<" cap lists, "<<splits<<" further splits."<<endl;
    return true;
}

int main(int argc,char **argv) {
    ios::sync_with_stdio(false);
    bool tables=argc==3 && string(argv[2])=="--tables";
    full_supply=argc==3 && string(argv[2])=="--full-supply";
    if ((!tables && !full_supply && argc!=2) || (string(argv[1])!="11" && string(argv[1])!="12")) return 2;
    stock=stoi(argv[1]);
    const int visit=stock==11 ? 369 : 344;
    read_cards();
    check_grids();
    check_finishes();
    if (full_supply) {
        target=visit;
        auto full=[](int n) {
            Word p=0;
            while (n--) p=16*p+stock;
            return p;
        };
        // Stop at the first root move. The two branches finish nonempty,
        // with at most stock-1 places between them. Compare both at full
        // supply, splitting on conflicts instead of generating drawers.
        for (int n=1; 2*n<stock; ++n) for (int m=n; n+m<stock; ++m)
            if (!exclude(full(n),full(m),126-n,126-m)) return 1;
        cout<<prices.size()<<" cap lists, "<<splits<<" splits, "<<proofs
            <<" sparse tables, "<<raised<<" raised boards, "<<absent
            <<" unaddressed finish lookups (both sweeps)."<<endl;
        for (auto [p,b]:prices) cout<<"price "<<b.price<<" "<<hex<<p<<dec<<"\n";
        return 0;
    }
    target=visit+1;  // include the known walk in the second comparison
    // All 63 nodes are placed. At most stock-2 remain on the other
    // side, so that side already needs 126-(stock-2) moves.
    int limit = target-2-(126-(stock-2));
    Drawer rows(cards.size());
    auto offers=frontier(limit, [&](int i,int t,Word p){
        rows.at(i).push_back(unpack(t,p));
    });
    verify_drawer(rows,offers,limit);
    rows.clear();
    cout<<offers.size()<<" offers before the pair test"<<endl;
    target=visit;
    if (!check_bound(offers)) return 1;
    cout<<"Search excluded visits under "<<target<<" with "<<stock<<" pennies."<<endl;
    cout<<proofs<<" sparse tables, "<<raised<<" raised boards, "
        <<predecessors<<" incoming moves checked."<<endl;
    if (tables) {
        for (auto [t,p]:offers) cout<<"offer "<<t<<" "<<hex<<p<<dec<<"\n";
        for (auto [p,b]:prices) cout<<"price "<<b.price<<" "<<hex<<p<<dec<<"\n";
    }
    ++target;
    if (check_bound(offers)) throw runtime_error("search excluded a checked visit");
    cout<<"As required, raising the proposed floor by one failed."<<endl;
    return 0;
}
