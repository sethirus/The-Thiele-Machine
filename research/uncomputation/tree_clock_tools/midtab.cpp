#include "mid_core.h"
int main(int argc,char**argv){
  int K=atoi(argv[1]), a=atoi(argv[2]), b=atoi(argv[3]);
  init(K);
  auto A=bfs(a,0), Bv=bfs(b,0);
  std::vector<long> best(64,LONG_MAX);
  for(auto&p:A){ if(!(p.first&1)) continue; int pc=popcount(p.first);
    auto it=std::lower_bound(Bv.begin(),Bv.end(),std::make_pair(p.first,-1));
    if(it==Bv.end()||it->first!=p.first) continue;
    long t=p.second+it->second; if(t<best[pc]) best[pc]=t; }
  printf("M %d %d %d :",K,a,b); long run=LONG_MAX;
  for(int c=1;c<=std::min(a,b);c++){ run=std::min(run,best[c]); printf(" %ld",run==LONG_MAX?-1:run);} printf("\n");
}
