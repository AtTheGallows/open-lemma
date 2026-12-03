#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <unordered_map>
#include <vector>

using State = std::uint64_t;
constexpr unsigned W=11, rowMask=(1u<<W)-1;
constexpr State memoryMask=(State(1)<<(5*W))-1;
std::unordered_map<State,int> table;
std::array<std::vector<unsigned>,8> rows;
std::array<std::vector<unsigned>,8*2048> legal;
unsigned weight(unsigned m){return __builtin_popcount(m);}
unsigned at(unsigned m,int x){return (m>>((x+22)%11))&1u;}
int cost(unsigned m){return 9-2*int(weight(m));}

bool horizontal(unsigned m){
  for(int x=0;x<11;x++){
    int count=0;
    for(int j=0;j<6;j++) count+=at(m,x+j);
    if(count<2)return false;
  }
  return true;
}

// x is the terminal column. The five earlier bits lie at x-j*d.
int required(State s){
  unsigned mask=0;
  for(int x=0;x<11;x++)for(int d=-1;d<=1;d++){
    unsigned hits=0;
    for(int j=1;j<=5;j++)hits+=at((s>>(11*(j-1)))&rowMask,x-j*d);
    if(!hits)return -1;
    if(hits==1)mask|=1u<<x;
  }
  return int(mask);
}
void covered(State s,int credit){
  assert(credit<=6);
  auto it=table.find(s);
  if(it==table.end())assert(required(s)<0);
  else assert(credit<=it->second);
}

unsigned long long seedCount=0;
void seed(State s,int credit,int depth){
  if(depth==6){covered(s,credit);++seedCount;return;}
  int mask=(depth==5)?required(s):0;
  if(mask<0)return;
  for(unsigned excess=0;excess<8;excess++){
    int next=credit+1-2*int(excess);
    if(next<=0)break;
    for(unsigned m:legal[2048*excess+mask]){
      if(depth==0){
        unsigned minimum=m;
        for(unsigned i=0;i<W;i++){
          unsigned shifted=0;
          for(unsigned x=0;x<W;x++) shifted|=at(m,x+i)<<x;
          minimum=std::min(minimum,shifted);
        }
        if(minimum!=m)continue;
      }
      seed(((s<<11)|m)&memoryMask,next,depth+1);
    }
  }
}

int main(){
  for(unsigned m=0;m<2048;m++)if(horizontal(m)){
    assert(weight(m)>=4);rows[weight(m)-4].push_back(m);
    for(unsigned f=0;f<2048;f++) if((f&m)==f)legal[2048*(weight(m)-4)+f].push_back(m);
  }
  std::ifstream file("pot.txt");State state;int val;
  while(file>>state>>val){assert(0<val && val<=6 && state<=memoryMask);assert(table.emplace(state,val).second);}
  assert(file.eof() && table.size()==1108627);
  seed(0,0,0);
  unsigned long long edges=0;
  for(const auto &[s,score]:table){
    int need=required(s);
    assert(need>=0);
    for(unsigned e=0;e<8;e++){
      int next=score+1-2*int(e);
      if(next<=0)break;
      for(unsigned m:legal[2048*e+need]){
        covered(((s<<11)|m)&memoryMask,next);++edges;
      }
    }
  }
  const unsigned period[]={198,1816,1121,398,1073,1682};
  unsigned holes=0;
  for(auto m:period)holes+=weight(m);
  assert(holes==27);
  for(int y=0;y<6;y++)for(int x=0;x<11;x++)for(auto step:std::array<std::array<int,2>,4>{{{1,0},{0,1},{1,1},{-1,1}}}){
    unsigned hits=0;for(int j=0;j<6;j++)hits+=at(period[(y+j*step[1])%6],x+j*step[0]);
    assert(hits>=2);
  }
  std::printf("Verified %zu potential entries, %llu six-row seeds and %llu transitions.\n",table.size(),seedCount,edges);
  std::puts("Witness: 27 holes in 66 cells; all 264 window starts and directions passed.");
}
