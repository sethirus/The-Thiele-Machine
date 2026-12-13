// Full BFS distance maps from the empty board on a height-K tree, for several rooms.
// mid K a b : prints M(K,a,b)=min_{B∋root,|B|<=b} d_a(0,B)+d_b(0,B), and related
#include <bits/stdc++.h>
using Board = unsigned __int128;
static int H, NODES;
static std::vector<Board> needs;
static std::vector<std::vector<uint64_t>> tables;
static inline Board bit(int n){return Board(1)<<n;}
static inline int popcount(Board b){return __builtin_popcountll((uint64_t)b)+__builtin_popcountll((uint64_t)(b>>64));}
static Board canonical(int h, Board b){
  if(!b||!h) return b;
  if(h<(int)tables.size()) return tables[h][(uint64_t)b];
  int width=(1<<h)-1; Board mask=(Board(1)<<width)-1;
  Board l=canonical(h-1,(b>>1)&mask), r=canonical(h-1,(b>>(width+1))&mask);
  if(l>r) std::swap(l,r);
  return (b&1)|(l<<1)|(r<<(width+1));
}
static void branches(int h,int root){ if(!h) return; int l=root+1,r=root+(1<<h); needs[root]=bit(l)|bit(r); branches(h-1,l); branches(h-1,r);}
void init(int h){H=h;NODES=(1<<(H+1))-1;needs.assign(NODES,0);branches(H,0);tables.clear();tables.push_back({0,1});
  for(int d=1;d<=std::min(3,H);++d){std::vector<uint64_t> t(uint64_t(1)<<((1<<(d+1))-1)); for(uint64_t b=0;b<t.size();++b) t[b]=(uint64_t)canonical(d,b); tables.push_back(std::move(t));}}
// returns sorted vector of (board,dist)
std::vector<std::pair<Board,int>> bfs(int S, Board start){
  std::vector<Board> prev, front{canonical(H,start)}, next; std::vector<std::pair<Board,int>> all;
  for(int depth=0;!front.empty();++depth){
    for(Board b:front) all.push_back({b,depth});
    next.clear();
    for(Board b:front){ bool full=popcount(b)>=S;
      for(int n=0;n<NODES;++n){ if((b&needs[n])!=needs[n]||(full&&!(b&bit(n)))) continue;
        Board c=canonical(H,b^bit(n));
        if(!std::binary_search(front.begin(),front.end(),c)&&!std::binary_search(prev.begin(),prev.end(),c)) next.push_back(c);} }
    std::sort(next.begin(),next.end()); next.erase(std::unique(next.begin(),next.end()),next.end());
    prev.swap(front); front.swap(next);
  }
  std::sort(all.begin(),all.end()); return all;
}
std::string name(Board b){ std::string s; // list nodes
  std::function<void(int,int,std::string)> rec=[&](int h,int r,std::string p){ if(b&bit(r)) s+=(p.empty()?"*":p)+" "; if(!h) return; rec(h-1,r+1,p+"L"); rec(h-1,r+(1<<h),p+"R");};
  rec(H,0,""); return s;}
