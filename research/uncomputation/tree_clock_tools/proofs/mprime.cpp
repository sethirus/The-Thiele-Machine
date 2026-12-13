// check (M'): max over W (root in W, |W|<=S-2, W reachable in room S-2) of d_{S-1}(W)-d_S(W), vs C(k,S-1)-C(k,S)
#include "mid_core.h"
int main(int argc,char**argv){ int K=atoi(argv[1]), S=atoi(argv[2]); init(K);
  auto A=bfs(S-2,0), B1=bfs(S-1,0), B0=bfs(S,0);
  auto get=[&](std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; };
  int worst=-1000; Board wb=0; long cnt=0;
  for(auto&p:A){ Board b=p.first; if(!(b&1)||popcount(b)>S-2) continue; cnt++; int d1=get(B1,b), d0=get(B0,b); if(d1-d0>worst){worst=d1-d0; wb=b;} }
  printf("k=%d S=%d: boards %ld, max d_{S-1}-d_S = %d at %s; C(k,S-1)-C(k,S) = %d\n",K,S,cnt,worst,name(wb).c_str(), get(B1,1)-get(B0,1));
}
