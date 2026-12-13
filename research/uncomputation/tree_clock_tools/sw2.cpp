// least clean/reach moves with at most K switches between left- and right-subtree activity (root moves don't count)
// sw2 H S K clean|reach ; boards canonical inside each child subtree (sides kept); h<=5
#include "mid_core.h"
int main(int argc,char**argv){
  int h=atoi(argv[1]), S=atoi(argv[2]), K=atoi(argv[3]); std::string mode=argv[4]; init(h);
  int half=(1<<h); int w=(1<<h)-1; Board mask=(Board(1)<<w)-1;
  auto canon2=[&](Board b){ Board l=canonical(h-1,(b>>1)&mask), r=canonical(h-1,(b>>half)&mask); return (b&1)|(l<<1)|(r<<half); };
  auto side=[&](int n){ return n==0?-1:(n<half?0:1); };
  auto pack=[&](Board b,int sw,int last){ return b | (Board(sw*3+last)<<100); };
  std::vector<Board> prev, front{pack(0,0,2)}, next;
  for(int d=0;!front.empty();d++){
    for(Board s:front){ Board b=s&((Board(1)<<100)-1); if(mode=="clean"? b==1 : (b&1)){ printf("sw H=%d S=%d K=%d %s = %d\n",h,S,K,mode.c_str(),d); return 0;} }
    next.clear();
    for(Board s:front){ Board b=s&((Board(1)<<100)-1); int code=(int)(s>>100); int sw=code/3,last=code%3; bool full=popcount(b)>=S;
      for(int n=0;n<NODES;n++){ if((b&needs[n])!=needs[n]||(full&&!(b&bit(n)))) continue;
        int sd=side(n); int nsw=sw, nl=last;
        if(sd>=0){ if(last!=2&&last!=sd) nsw++; nl=sd; }
        if(nsw>K) continue;
        Board t=pack(canon2(b^bit(n)),nsw,nl);
        if(!std::binary_search(front.begin(),front.end(),t)&&!std::binary_search(prev.begin(),prev.end(),t)) next.push_back(t);} }
    std::sort(next.begin(),next.end()); next.erase(std::unique(next.begin(),next.end()),next.end());
    prev.swap(front); front.swap(next);
  }
  printf("sw H=%d S=%d K=%d %s = inf\n",h,S,K,mode.c_str());
}
