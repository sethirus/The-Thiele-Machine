// side-aware exact distances, optimal-play DAG analysis for reach.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t B;
int H,S,N; vector<B> needs; int half;
string lab(int h,int r,int n){ if(n==r) return "*"; int rt=r+(1<<h); if(n<rt) return "L"+(n==r+1?string():lab(h-1,r+1,n)); return "R"+(n==rt?string():lab(h-1,rt,n)); }
void br(int h,int r){ if(!h) return; int l=r+1,rr=r+(1<<h); needs[r]=(1ULL<<l)|(1ULL<<rr); br(h-1,l); br(h-1,rr);}
B LM,RM;
template<class F> void nb(B b,F f){ bool full=__builtin_popcountll(b)>=S; for(int n=0;n<N;n++){ if((b&needs[n])!=needs[n]) continue; if(full && !(b>>n&1)) continue; f(b^(1ULL<<n),n);} }
unordered_map<B,int> bfs(vector<B> starts){ unordered_map<B,int> d; deque<B> q; for(B s:starts){d[s]=0;q.push_back(s);} while(!q.empty()){B b=q.front();q.pop_front(); int db=d[b]; nb(b,[&](B c,int n){ if(!d.count(c)){d[c]=db+1;q.push_back(c);} });} return d; }
int main(int argc,char**argv){ H=atoi(argv[1]);S=atoi(argv[2]); N=(1<<(H+1))-1; needs.assign(N,0); br(H,0); half=1<<H;
  LM=((1ULL<<half)-1)&~1ULL; RM=((1ULL<<N)-1)&~LM&~1ULL;
  auto d0=bfs({0}); vector<B> goals; for(auto&p:d0) if(p.first&1) goals.push_back(p.first);
  auto dg=bfs(goals); int OPT=dg[0]; printf("OPT %d boards %zu\n",OPT,d0.size());
  // DAG: optimal boards, no root except end
  auto onopt=[&](B b){ auto a=d0.find(b), c=dg.find(b); return a!=d0.end()&&c!=dg.end()&&a->second+c->second==OPT; };
  // DP: min switches; also collect u at t*. state: board, lastside(0,1,2), switches; just do memo of (board,last)->min switches to end
  map<pair<B,int>,int> memo;
  function<int(B,int)> ms=[&](B b,int last)->int{ if(b&1) return 0; auto k=make_pair(b,last); auto it=memo.find(k); if(it!=memo.end()) return it->second; int best=1e9; int db=d0[b];
    nb(b,[&](B c,int n){ if(!onopt(c)||d0[c]!=db+1) return; int sd= n==0?2:(n<half?0:1); int nl=last,add=0; if(sd!=2){ if(last!=2&&last!=sd) add=1; nl=sd;} best=min(best,add+ms(c,nl)); }); return memo[k]=best; };
  printf("min switches among optimal: %d\n",ms(0,2));
  // enumerate u at t*: state (board, first side f, flag) flag: 0 before t*, 1.. after with u code
  set<string> us; set<tuple<B,int,int>> seen; long viol=0;
  function<void(B,int,int)> go=[&](B b,int f,int flag){ auto k=make_tuple(b,f,flag); if(seen.count(k)) return; seen.insert(k); if(b&1) return; int db=d0[b];
    nb(b,[&](B c,int n){ if(!onopt(c)||d0[c]!=db+1) return; int nf=f, nfl=flag; bool Ln=(c&LM)!=0, Rn=(c&RM)!=0;
      if(nf<0){ if(Ln) nf=0; if(Rn) nf=1; }
      if(((b&LM)&&!Ln)||((b&RM)&&!Rn)) viol++;
      if(nfl==0 && nf>=0){ B X = nf==0? (c&RM):(c&LM); B Y= nf==0?(c&LM):(c&RM); if(__builtin_popcountll(X)==S-1){ int u=__builtin_ctzll(Y); nfl=1+u; us.insert(lab(H,0,u)+(nf==0?" (L first)":" (R first)")+" popY="+to_string(__builtin_popcountll(Y))); } }
      go(c,nf,nfl); }); };
  go(0,-1,0); printf("empty-return violations %ld\nu at t*:\n",viol); for(auto&s:us) printf("  %s\n",s.c_str());
}
