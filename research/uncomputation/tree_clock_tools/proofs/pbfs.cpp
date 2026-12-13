// Parallel layer-by-layer breadth-first search over boards (up to the subtree swaps) of the height-H tree in S slots,
// from one board to several.  pbfs H S [FROM] [TO1;TO2;...]   boards: empty, root, child (one child of the root alone),
// or a comma-separated list of nodes as paths (* for the root, then L/R); @FILE reads one goal per line;
// STOPLAST=1 stops once the last goal is found.  Prints each distance when it is found.
// Uses all cores (THREADS=n to limit).  Heights up to 6.  Same search as ../../tree_clock.cpp, parallel, with several goals.
#include <bits/stdc++.h>
#include <thread>
using Board = unsigned __int128;
static int H,S,NODES; static std::vector<Board> needs; static std::vector<std::vector<uint64_t>> tables;
static inline Board bit(int n){return Board(1)<<n;}
static inline int popcount(Board b){return __builtin_popcountll((uint64_t)b)+__builtin_popcountll((uint64_t)(b>>64));}
static Board canonical(int h, Board b){ if(!b||!h) return b; if(h<(int)tables.size()) return tables[h][(uint64_t)b];
  int width=(1<<h)-1; Board mask=(Board(1)<<width)-1; Board l=canonical(h-1,(b>>1)&mask), r=canonical(h-1,(b>>(width+1))&mask);
  if(l>r) std::swap(l,r); return (b&1)|(l<<1)|(r<<(width+1)); }
static void branches(int h,int root){ if(!h) return; int l=root+1,r=root+(1<<h); needs[root]=bit(l)|bit(r); branches(h-1,l); branches(h-1,r);}
static Board parse(const char*s){ std::string t=s; if(t=="empty") return 0; if(t=="root") return 1; if(t=="child") return bit(1);
  // path list like "L,LR,R"
  Board b=0; std::stringstream ss(t); std::string p; while(std::getline(ss,p,',')){ int r=0,h=H; if(p=="*"){b|=1;continue;} for(char c:p){ if(c=='L') r=r+1; else r=r+(1<<h); h--; } b|=bit(r);} return b; }
int main(int argc,char**argv){ H=atoi(argv[1]); S=atoi(argv[2]); NODES=(1<<(H+1))-1; needs.assign(NODES,0); branches(H,0);
  tables.push_back({0,1}); for(int d=1;d<=std::min(3,H);++d){ std::vector<uint64_t> t(uint64_t(1)<<((1<<(d+1))-1)); for(uint64_t b=0;b<t.size();++b) t[b]=(uint64_t)canonical(d,b); tables.push_back(std::move(t)); }
  Board start=canonical(H,argc>3?parse(argv[3]):0);
  std::vector<Board> goals; std::vector<std::string> gname; { std::string g=argc>4?argv[4]:"root";
    if(!g.empty()&&g[0]=='@'){ std::ifstream f(g.substr(1)); std::string line,all; while(std::getline(f,line)) if(!line.empty()) all+=(all.empty()?"":";")+line; g=all; }
    std::stringstream ss(g); std::string p; while(std::getline(ss,p,';')){ goals.push_back(canonical(H,parse(p.c_str()))); gname.push_back(p);} }
  std::vector<long> found(goals.size(),-1); size_t nfound=0;
  int T=std::thread::hardware_concurrency(); if(getenv("THREADS")) T=atoi(getenv("THREADS"));
  std::vector<Board> prev, front{start}; long total=0;
  for(long depth=0;!front.empty();++depth){
    total+=front.size();
    for(size_t g=0;g<goals.size();g++) if(found[g]<0&&std::binary_search(front.begin(),front.end(),goals[g])){ found[g]=depth; nfound++; printf("H=%d S=%d from %s to %s dist=%ld boards=%ld\n",H,S,argc>3?argv[3]:"empty",gname[g].c_str(),depth,total); fflush(stdout);}
    if(nfound==goals.size() || (getenv("STOPLAST") && found.back()>=0)) return 0;
    if(depth%50==0){ fprintf(stderr,"  depth %ld layer %zu total %ld\n",depth,front.size(),total); }
    // Expand the layer in chunks so that memory stays near the size of the next layer.
    auto merge2=[](std::vector<Board>&x,std::vector<Board>&y){ std::vector<Board> m; m.reserve(x.size()+y.size());
      std::set_union(x.begin(),x.end(),y.begin(),y.end(),std::back_inserter(m)); std::vector<Board>().swap(x); std::vector<Board>().swap(y); return m; };
    std::vector<std::vector<Board>> stack;   // sorted runs, sizes roughly decreasing
    const size_t CH=size_t(1)<<21;
    for(size_t c0=0;c0<front.size();c0+=CH){ size_t c1=std::min(front.size(),c0+CH);
      std::vector<std::vector<Board>> loc(T); std::vector<std::thread> th;
      for(int t=0;t<T;t++) th.emplace_back([&,t]{ auto&out=loc[t]; size_t lo=c0+(c1-c0)*t/T, hi=c0+(c1-c0)*(t+1)/T;
        for(size_t i=lo;i<hi;i++){ Board b=front[i]; bool full=popcount(b)>=S;
          for(int n=0;n<NODES;n++){ if((b&needs[n])!=needs[n]||(full&&!(b&bit(n)))) continue; out.push_back(canonical(H,b^bit(n))); } }
        std::sort(out.begin(),out.end()); out.erase(std::unique(out.begin(),out.end()),out.end());
        std::vector<Board> keep; keep.reserve(out.size());
        for(Board c:out) if(!std::binary_search(front.begin(),front.end(),c)&&!std::binary_search(prev.begin(),prev.end(),c)) keep.push_back(c);
        out.swap(keep); });
      for(auto&x:th) x.join();
      while(loc.size()>1){ std::vector<std::vector<Board>> nl((loc.size()+1)/2); std::vector<std::thread> mt;
        for(size_t i=0;i<loc.size();i+=2){ if(i+1==loc.size()){ nl[i/2].swap(loc[i]); continue; } mt.emplace_back([&,i]{ nl[i/2]=merge2(loc[i],loc[i+1]); }); }
        for(auto&x:mt) x.join(); loc.swap(nl); }
      stack.push_back(std::move(loc[0]));
      while(stack.size()>1 && stack[stack.size()-2].size()<=2*stack.back().size()){ auto m=merge2(stack[stack.size()-2],stack.back()); stack.pop_back(); stack.back()=std::move(m); }
    }
    while(stack.size()>1){ auto m=merge2(stack[stack.size()-2],stack.back()); stack.pop_back(); stack.back()=std::move(m); }
    std::vector<Board> next; if(!stack.empty()) next.swap(stack[0]);
    prev.swap(front); front.swap(next);
  }
  printf("H=%d S=%d dist=inf boards=%ld\n",H,S,total); return 0; }
