#include <cstdint>
#include <array>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <unordered_map>
using namespace std;
const int W=11,F=(1<<W)-1;
int gain,cost,maxCredit=0,certificateHeight=0;
int masks[W+1][3][2048];
vector<int> choices[8][2048];
vector<int> path;
using State=uint64_t;
const State keep=(State(1)<<(W*5))-1;
unordered_map<State,int> best;
int rot(int m,int d){d=(d%W+W)%W;return ((m<<d)|(m>>(W-d)))&F;}
int required(State s){
 int forced=0;
 for(int d=0;d<3;d++){
  int once=0,twice=0;auto t=s;
  for(int j=1;j<=5;j++){int a=masks[j][d][t&F];twice|=once&a;once|=a;t>>=W;}
  if(once!=F)return -1;
  forced|=F^twice;
 }
 return forced;
}
void visit(State s,int score,int len){
 maxCredit=max(maxCredit,score);certificateHeight=max(certificateHeight,len);
 int req=(len>=5?required(s):0);if(req<0)return;
 if(len>=6){
   if(score>15*cost || len>1500){
     printf("threshold %d %d\n",score,len);
     for(auto m:path)printf("%d ",m);
     puts("");exit(3);
   }
   auto [it,fresh]=best.emplace(s,score);
   if(!fresh){if(it->second>=score)return;it->second=score;}
 }
 for(int e=0;e<=7 && score+gain-cost*e>0;e++)
  for(auto m:choices[e][req]){
   if(!len){bool canon=true;for(int j=1;j<W;j++)if(rot(m,j)<m)canon=false;if(!canon)continue;}
   path.push_back(m);
   visit(((s<<W)|m)&keep,score+gain-cost*e,len+1);
   path.pop_back();
  }
}
int main(int argc,char**argv){gain=atoi(argv[1]);cost=atoi(argv[2]);
 for(int m=0;m<=F;m++){
  for(int j=1;j<=5;j++)for(int d=0;d<3;d++)masks[j][d][m]=rot(m,j*(d-1));
  bool ok=true;for(int i=0;i<W;i++)if(__builtin_popcount(rot(m,i)&63)<2)ok=false;
  if(!ok)continue;
  int sub=m;for(;;){choices[__builtin_popcount(m)-4][sub].push_back(m);if(!sub)break;sub=(sub-1)&m;}
 }
 visit(0,0,0);
 FILE *fp=fopen("pot.txt","w");for(auto [k,v]:best)fprintf(fp,"%llu %d\n",(unsigned long long)k,v);fclose(fp);
 printf("gain %d cost %d maxCredit %d height %d stored %zu\n",gain,cost,maxCredit,certificateHeight,best.size());
}
