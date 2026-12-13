#include "../mid_core.h"
// for W in M' set: d_a(W) and e_a(W) = dist(W,{root}) for a=rho..rho+3
int main(int argc,char**argv){ int K=atoi(argv[1]), rho=atoi(argv[2]); init(K);
  std::vector<std::vector<std::pair<Board,int>>> D,E; for(int a=rho;a<=rho+3;a++){ D.push_back(bfs(a,0)); E.push_back(bfs(a,1)); }
  auto get=[&](std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; };
  printf("C: "); for(auto&v:D) printf("%d ",get(v,1)); printf("\n");
  for(auto&p:D[0]){ Board b=p.first; if(!(b&1)||popcount(b)>rho) continue; printf("%-36s d:",name(b).c_str()); for(auto&v:D) printf(" %d",get(v,b)); printf("  e:"); for(auto&v:E) printf(" %d",get(v,b)); printf("\n"); }
}
