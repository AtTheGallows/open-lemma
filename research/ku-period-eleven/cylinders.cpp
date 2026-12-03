#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <unordered_map>
using namespace std;
struct Key{uint64_t lo;int hi;bool operator==(const Key& b) const{return lo==b.lo&&hi==b.hi;}};
struct Hash{size_t operator()(Key a)const{return a.lo^(uint64_t(a.hi)*11995408973635179863ull);}};
int w,mask,k,arr[10000],powW[10];vector<int> light;vector<vector<int>> supers;
unordered_map<Key,int,Hash> height;
vector<array<int,6>> seeds;long long num=0,firsts=0;
int rotate(int m,int d){d=(d%w+w)%w;return (m<<d|m>>(w-d))&mask;}
Key key(int j){uint64_t s=0;for(int i=j-4;i<j;i++)s=(s<<w)|arr[i];return {s,arr[j-5]};}
int force(int j){int need=0;for(int d=-1;d<=1;d++){int a=0,b=0;for(int i=1;i<=5;i++){int m=rotate(arr[j-i],d*i);b|=a&m;a|=m;}if(a!=mask)return -1;need|=mask^b;}return need;}
int extend(int j){
 auto s=key(j);auto it=height.find(s);
 if(it!=height.end()){
  if(it->second==-1){
   int a=5;while(!(key(a)==s))a++;
   printf("cycle %d rows:",j-a);for(int i=a;i<j;i++)printf(" %d",arr[i]);puts("");exit(0);}
  return it->second;
 }
 height.emplace(s,-1);
 int need=force(j),h=0;
 if(need>=0)for(int m:supers[need]){arr[j]=m;h=max(h,1+extend(j+1));}
 height[s]=h;return h;
}
int longest=0;
void prefix(int j, array<int,3> once,array<int,3> twice){
 if(j==4){
  // An untouched line must meet both remaining rows.
  int must[2]={};
  for(int d=-1;d<=1;d++)for(int t=0;t<2;t++)must[t]|=rotate(mask^once[d+1],d*(4+t));
  int t=supers[must[0]].size()>supers[must[1]].size();
  if(supers[must[1-t]].empty())return;
  for(int m:supers[must[t]]){
   int req=0;
   for(int d=-1;d<=1;d++){
    int aligned=rotate(m,-d*(4+t));
    req|=rotate(mask^(twice[d+1]|(once[d+1]&aligned)),d*(5-t));
   }
   arr[4+t]=m;
   for(int other:supers[req]){
    arr[5-t]=other;num++;
    if(num<=20){printf("seed:");for(int i=0;i<6;i++)printf(" %d",arr[i]);puts("");}
    auto h=6+extend(6);if(h>longest){longest=h;printf("height %d\n",h);fflush(stdout);}
   }
  }
  return;
 }
 for(int m:light){
  if(!j){bool canonical=true;for(int x=1;x<w;x++)if(rotate(m,x)<m)canonical=false;if(!canonical)continue;}
  arr[j]=m;
  auto a=once,b=twice;for(int d=-1;d<=1;d++){int z=rotate(m,-d*j);b[d+1]|=a[d+1]&z;a[d+1]|=z;}
  prefix(j+1,a,b);
 }
}
int main(int argc,char**argv){
 w=atoi(argv[1]);k=atoi(argv[2]);mask=(1<<w)-1;supers.resize(mask+1);
 for(int m=0;m<=mask;m++){
  if(__builtin_popcount(m)!=k)continue;
  bool ok=true;for(int x=0;x<w;x++)if(__builtin_popcount(rotate(m,x)&63)<2)ok=false;
  if(!ok)continue;light.push_back(m);
  for(int f=m;;f=(f-1)&m){supers[f].push_back(m);if(!f)break;}
 }
 prefix(0,{},{});
 printf("width %d weight %d masks %zu normalized seeds %lld longest %d states %zu\n",w,k,light.size(),num,longest,height.size());
}
