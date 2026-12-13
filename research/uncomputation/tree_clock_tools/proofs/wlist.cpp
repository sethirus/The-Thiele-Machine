// Boards W holding the root among at most rho pennies that are reachable in rho slots (rho = least reach room),
// with d_rho, d_{rho+1}, d_{rho+2} and the gap d_{rho+1}-d_{rho+2}.  usage: wlist K rho [0 = list only]
// wlist 2 4, wlist 3 5, wlist 4 6 are instant; wlist 6 9 0 lists the 197,617 boards at height 6 (minutes).
#include "../mid_core.h"
static int get(std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; }
int main(int argc,char**argv){ int K=atoi(argv[1]), rho=atoi(argv[2]); int full=argc>3?atoi(argv[3]):1; init(K);
  auto A=bfs(rho,0); std::vector<std::pair<Board,int>> B1,B2; if(full){ B1=bfs(rho+1,0); B2=bfs(rho+2,0);} long n=0;
  printf("k=%d rho=%d: %zu boards reachable\n",K,rho,A.size());
  for(auto&p:A){ Board b=p.first; if(!(b&1)||popcount(b)>rho) continue; n++;
    if(full) printf("  %-40s d%d=%d d%d=%d d%d=%d gap=%d\n",name(b).c_str(),rho,p.second,rho+1,get(B1,b),rho+2,get(B2,b),get(B1,b)-get(B2,b));
    else { // print in pbfs path syntax
      std::string s=name(b); for(char&c:s) if(c==' ') c=','; if(!s.empty()&&s.back()==',') s.pop_back(); printf("  %s d%d=%d\n",s.c_str(),rho,p.second);} }
  printf("  %ld boards W\n",n);
}
