// Build: g++ -O3 -march=native -o exbound exbound.cpp ; run: exbound K rho(K), e.g. exbound 4 6 (clean at height K+1)
// Lower bound for exceptional clean plays at height h = k+1, room S = rho+2 (k not a reach-jump height):
//   EB = 2 C(k,rho+1) + 1 + min_Z [ d_S(Z) + max( d_{rho+1}(Z), e(Z) ) ],  Z one or two pennies,
//   e(Z) = min over B holding the root, reachable in rho, of dist_{rho+1}(Z,B) + d_rho(B).
#include "../mid_core.h"
#include <map>
int get(std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; }
int main(int argc,char**argv){ int k=atoi(argv[1]), rho=atoi(argv[2]); init(k); int S=rho+2;
  auto D0=bfs(rho,0), D1=bfs(rho+1,0), D2=bfs(S,0);
  // Dial: seeds B (root held, in D0) with weight d_rho(B); edges in room rho+1
  std::map<Board,int> e; std::vector<std::vector<Board>> bucket(1);
  for(auto&p:D0) if(p.first&1){ if((int)bucket.size()<=p.second) bucket.resize(p.second+1); bucket[p.second].push_back(p.first);} 
  for(size_t d=0; d<bucket.size(); d++){ for(size_t i=0;i<bucket[d].size();i++){ Board b=bucket[d][i]; if(e.count(b)) continue; e[b]=d; bool full=popcount(b)>=rho+1;
      for(int n=0;n<NODES;++n){ if((b&needs[n])!=needs[n]||(full&&!(b&bit(n)))) continue; Board c=canonical(H,b^bit(n)); if(!e.count(c)){ if(bucket.size()<=d+1) bucket.resize(d+2); bucket[d+1].push_back(c);} } } }
  int C1=get(D1,1), C2=get(D2,1); int M1=1<<30; for(auto&p:D0) if(p.first&1){ int x=get(D1,p.first); if(x>=0) M1=std::min(M1,x+p.second);} 
  int best=1<<30; Board bz=0;
  for(auto&p:D2){ int pc=popcount(p.first); if(pc<1||pc>2) continue; int d1=get(D1,p.first); auto it=e.find(p.first); int ez=it==e.end()?(1<<29):it->second;
    int v=p.second+std::max(d1<0?(1<<29):d1,ez); if(v<best){best=v;bz=p.first;} }
  int F=C2+C1+1+M1;
  printf("k=%d rho=%d: C(k,rho+2)=%d C(k,rho+1)=%d M1=%d F=%d ; exceptional bound EB=%d (at Z=%s)\n",k,rho,C2,C1,M1,F,2*C1+1+best,name(bz).c_str());
}
