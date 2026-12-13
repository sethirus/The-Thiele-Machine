// Least exceptional clean play at room S on height h: in the first half (before the single root placement)
// one side Y holds all S pennies, and in the second half Y empties before the other side X.
// Plays in which a subtree empties and restarts within a half are excluded (an optimal play has none).
// Side-aware canonical boards (the two children of the root are not swapped).
// Build: g++ -O3 -march=native -o exceptional exceptional.cpp ; run: exceptional H S, e.g. exceptional 4 7
#include "../mid_core.h"
#include <unordered_map>
struct H128{ size_t operator()(Board b) const { uint64_t x=(uint64_t)b ^ ((uint64_t)(b>>64))*0x9E3779B97F4A7C15ULL; x^=x>>31; x*=0xBF58476D1CE4E5B9ULL; x^=x>>29; return x; } };
int half,w; Board mask;
Board canon2(Board b){ Board l=canonical(H-1,(b>>1)&mask), r=canonical(H-1,(b>>half)&mask); return (b&1)|(l<<1)|(r<<half); }
// tag in bits 120..: mode fill: 0 none,1 L filled,2 R filled (first filler). mode first: 0 none, 1 L started first, 2 R first
std::unordered_map<Board,int,H128> run(int S, int mode){
  std::unordered_map<Board,int,H128> d; std::vector<Board> q; d[0]=0; q.push_back(0); Board TM=Board(3)<<120;
  for(size_t i=0;i<q.size();i++){ Board st=q[i]; int ds=d[st]; Board b=st&~TM; int tag=(int)(st>>120); bool full=popcount(b)>=S;
    for(int n=1;n<NODES;++n){ if((b&needs[n])!=needs[n]||(full&&!(b&bit(n)))) continue;
      Board c=canon2(b^bit(n)); int nt=tag;
      { bool bl=((b>>1)&mask)!=0, br=((b>>half)&mask)!=0, cl=((c>>1)&mask)!=0, cr=((c>>half)&mask)!=0; if((bl&&!cl)||(br&&!cr)) continue; }
      if(nt==0){ int pl=popcount((c>>1)&mask), pr=popcount((c>>half)&mask);
        if(mode==0){ if(pl>=S) nt=1; else if(pr>=S) nt=2; }
        else { if(pl>0) nt=1; else if(pr>0) nt=2; } }
      Board t=c|(Board(nt)<<120); if(!d.count(t)){ d[t]=ds+1; q.push_back(t);} } }
  return d;
}
int main(int argc,char**argv){ int h=atoi(argv[1]), S=atoi(argv[2]); init(h); half=1<<h; w=half-1; mask=(Board(1)<<w)-1; Board TM=Board(3)<<120;
  auto A=run(S,0), B=run(S-1,1);
  std::unordered_map<Board,int,H128> Bx[3]; for(auto&p:B){ int t=(int)(p.first>>120); Board b=p.first&~TM; auto it=Bx[t].find(b); if(it==Bx[t].end()||it->second>p.second) Bx[t][b]=p.second; }
  int ex=INT_MAX, all=INT_MAX;
  for(auto&p:A){ Board b=p.first&~TM; int t=(int)(p.first>>120); if(!(b&bit(1))||!(b&bit(half))) continue;
    for(int qt=1;qt<=2;qt++){ auto it=Bx[qt].find(b); if(it==Bx[qt].end()) continue; int v=p.second+1+it->second; all=std::min(all,v);
      // Y = filler side t; exceptional if in reversed second half the other side (X) starts first: qt != t
      if(t!=0 && qt!=t) ex=std::min(ex,v); } }
  printf("h=%d S=%d: clean %d ; least exceptional play %d\n",h,S,all,ex);
}
