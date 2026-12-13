// The lone-penny fact (*) of tree-clock.md: on a height-K tree, a play that starts from one penny q
// other than the root and reaches the root has a board of at least rho(K) pennies.
// All nodes at one depth are alike under the tree's symmetries, so one start per depth covers every q.
//   lonepenny K      prints rho(K) and, for each depth, the least room in which the root is reachable from q
//   lonepenny K S    only checks that the root is not reachable from q in S slots, for each depth (use S = rho(K)-1)
// Build: g++ -O3 -march=native -o lonepenny lonepenny.cpp   (from this directory)
#include "../mid_core.h"
#include <unordered_set>
struct H128{ size_t operator()(Board b) const { uint64_t x=(uint64_t)b ^ ((uint64_t)(b>>64))*0x9E3779B97F4A7C15ULL; x^=x>>31; x*=0xBF58476D1CE4E5B9ULL; x^=x>>29; return x; } };
static bool reaches(Board start,int S,size_t*seenOut=nullptr){ std::unordered_set<Board,H128> seen; std::vector<Board> st{canonical(H,start)}; seen.insert(st[0]); bool hit=false;
  while(!st.empty()){ Board b=st.back(); st.pop_back(); if(b&1){hit=true;break;} bool full=popcount(b)>=S;
    for(int n=0;n<NODES;++n){ if((b&needs[n])!=needs[n]||(full&&!(b&bit(n)))) continue; Board c=canonical(H,b^bit(n)); if(seen.insert(c).second) st.push_back(c);} }
  if(seenOut) *seenOut=seen.size(); return hit; }
int main(int argc,char**argv){ int K=atoi(argv[1]); init(K);
  if(argc>2){ int S=atoi(argv[2]); int node=0; bool ok=true;
    for(int d=1;d<=K;d++){ node++; size_t n; bool hit=reaches(bit(node),S,&n); if(hit) ok=false;
      printf("height %d, %d slots, lone penny at depth %d: root %s (%zu boards)\n",K,S,d,hit?"REACHED":"not reached",n); fflush(stdout);} 
    printf("%s\n",ok?"ok":"VIOLATION"); return ok?0:1; }
  int rho=1; while(!reaches(0,rho)) rho++; printf("height %d: rho=%d; least room from a lone penny at depth",K,rho);
  bool ok=true; int node=0;
  for(int d=1;d<=K;d++){ node++; int r=std::max(1,rho-1); while(!reaches(bit(node),r)) r++; printf(" %d:%d",d,r); if(r<rho) ok=false; }
  printf("  -> %s\n", ok?"all >= rho":"VIOLATION"); return ok?0:1;
}
