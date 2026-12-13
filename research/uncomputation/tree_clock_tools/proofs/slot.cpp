#include "../mid_core.h"
// max over W reachable in room a of d_a(W)-d_{a+1}(W), vs C(k,a)-C(k,a+1); also restricted to root in W
int main(int argc,char**argv){ int K=atoi(argv[1]), a0=atoi(argv[2]), a1=atoi(argv[3]); init(K);
  auto get=[&](std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; };
  auto prev=bfs(a0,0);
  for(int a=a0;a<a1;a++){ auto nx=bfs(a+1,0); int worst=-1,wr=-1; Board wb=0,wbr=0;
    for(auto&p:prev){ int d=get(nx,p.first); int df=p.second-d; if(df>worst){worst=df;wb=p.first;} if((p.first&1)&&df>wr){wr=df;wbr=p.first;} }
    printf("k=%d a=%d: C diff %d ; max all W %d (%s) ; max root W %d (%s)\n",K,a,get(prev,1)-get(nx,1),worst,name(wb).c_str(),wr,name(wbr).c_str());
    prev.swap(nx);} }
