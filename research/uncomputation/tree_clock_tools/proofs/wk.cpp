// k-height tree: collect W_k = boards holding root reachable in room rho (with d_rho),
// then layered parallel BFS in rooms rho+1, rho+2 recording d(W) for each W and C (root alone).
#include "../mid_core.h"
#include <parallel/algorithm>
#include <omp.h>
std::vector<Board> layered(int S, std::vector<Board> targets, std::vector<int>& dist, int& clean, long maxdepth){
  std::sort(targets.begin(),targets.end()); dist.assign(targets.size(),-1); clean=-1; size_t left=targets.size();
  std::vector<Board> prev, front{0}, next; long total=0;
  for(long depth=0; !front.empty() && depth<=maxdepth; ++depth){
    total+=front.size();
    for(size_t i=0;i<targets.size();i++) if(dist[i]<0 && std::binary_search(front.begin(),front.end(),targets[i])){dist[i]=depth; left--;}
    if(clean<0 && std::binary_search(front.begin(),front.end(),(Board)1)) clean=depth;
    if(left==0 && clean>=0) break;
    int T=omp_get_max_threads(); std::vector<std::vector<Board>> loc(T);
    #pragma omp parallel
    { int t=omp_get_thread_num(); auto& L=loc[t];
      #pragma omp for schedule(dynamic,4096)
      for(size_t i=0;i<front.size();i++){ Board b=front[i]; bool full=popcount(b)>=S;
        for(int n=0;n<NODES;++n){ if((b&needs[n])!=needs[n]||(full&&!(b&bit(n)))) continue;
          Board c=canonical(H,b^bit(n));
          if(!std::binary_search(front.begin(),front.end(),c)&&!std::binary_search(prev.begin(),prev.end(),c)) L.push_back(c);} } }
    next.clear(); size_t tot=0; for(auto&L:loc) tot+=L.size(); next.reserve(tot); for(auto&L:loc){ next.insert(next.end(),L.begin(),L.end()); std::vector<Board>().swap(L);} 
    __gnu_parallel::sort(next.begin(),next.end()); next.erase(std::unique(next.begin(),next.end()),next.end());
    prev.swap(front); front.swap(next);
    if(depth%50==0){ fprintf(stderr,"S=%d depth %ld front %zu total %ld left %zu\n",S,depth,front.size(),total,left); }
  }
  fprintf(stderr,"S=%d done total %ld\n",S,total);
  return targets;
}
int main(int argc,char**argv){ int K=atoi(argv[1]), rho=atoi(argv[2]); int extra=argc>3?atoi(argv[3]):2; init(K);
  auto A=bfs(rho,0); std::vector<Board> W; std::vector<int> d0;
  for(auto&p:A) if((p.first&1)&&popcount(p.first)<=rho){W.push_back(p.first);} 
  std::sort(W.begin(),W.end());
  for(Board b:W){ auto it=std::lower_bound(A.begin(),A.end(),std::make_pair(b,-1)); d0.push_back(it->second);} 
  std::vector<std::pair<Board,int>>().swap(A);
  printf("k=%d rho=%d |W|=%zu\n",K,rho,W.size()); fflush(stdout);
  std::vector<std::vector<int>> D{d0}; std::vector<int> Cs{-1};
  for(int e=1;e<=extra;e++){ std::vector<int> dist; int cl; layered(rho+e,W,dist,cl,100000); D.push_back(dist); Cs.push_back(cl); printf("room %d clean %d\n",rho+e,cl); fflush(stdout);} 
  for(size_t i=0;i<W.size();i++){ printf("%-60s",name(W[i]).c_str()); for(auto&v:D) printf(" %d",v[i]); printf("\n"); }
}
