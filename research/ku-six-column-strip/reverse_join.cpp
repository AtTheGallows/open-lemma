#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <unordered_map>
#include <vector>
using State = uint32_t;
std::unordered_map<State, int> listed;
std::unordered_map<State, std::vector<int>> pred;
std::array<bool,4096> horizontal;
int maskAt(State s,int ago){return (s>>(6*ago))&63;}
int pop(int x){return __builtin_popcount(x);}
int potential(State s){
    auto it=listed.find(s);
    if(it!=listed.end()) return it->second;
    int value=1;
    for(int i=0;i<5 && pop(maskAt(s,i))==2;i++) ++value;
    return value;
}
const std::vector<int>& predecessors(State s){
    auto it=pred.find(s);
    if(it!=pred.end())return it->second;
    std::vector<int> result;
    int last=maskAt(s,0);
    int needed=0;
    for(int x=0;x<6;x++)for(int dx=-1;dx<=1;dx++){
        int end=x+5*dx;
        if(end<0 || end>=6)continue;
        int hits=0;
        for(int i=1;i<=5;i++) hits+=(maskAt(s,5-i)>>(x+dx*i))&1;
        if(!hits)return pred.emplace(s,std::move(result)).first->second;
        if(hits==1)needed|=1<<x;
    }
    for(int m=0;m<64;m++){
        if(pop(m)<2 || (m&needed)!=needed)continue;
        State previous=(State(m)<<24)|(s>>6);
        if(potential(previous)+1-7*(pop(last)-2)==potential(s))result.push_back(m);
    }
    return pred.emplace(s,std::move(result)).first->second;
}
bool hasPrefix(State l,State r,int depth){
    if(!depth)return true;
    unsigned required=0;
    for(int x=0;x<12;x++)for(int dx:{-1,1}){
        int end=x+5*dx;
        if(end<0 || end>=12 || (x<6)==(end<6))continue;
        int hits=0;
        for(int j=1;j<=5;j++){
            int c=x+dx*j;
            hits+=(maskAt(c<6?l:r,5-j)>>(c%6))&1;
        }
        if(!hits)return false;
        if(hits==1)required|=1u<<x;
    }
    auto& left=predecessors(l);
    auto& right=predecessors(r);
    for(auto a:left)for(auto b:right){
        unsigned mask=a|(b<<6);
        if(!horizontal[mask] || (mask&required)!=required)continue;
        if(hasPrefix((State(a)<<24)|(l>>6),(State(b)<<24)|(r>>6),depth-1))return true;
    }
    return false;
}
int main(int argc,char**argv){
    assert(argc==2);
    std::ifstream cert("cert-nonnegative.txt");State s;int v;
    while(cert>>s>>v)listed[s]=v;
    assert(listed.size()==69751);
    for(int m=0;m<4096;m++){
        horizontal[m]=true;
        for(int x=0;x<7;x++)if(pop((m>>x)&63)<2)horizontal[m]=false;
    }
    std::ifstream in(argv[1],std::ios::binary);
    assert(in.good());
    State pair[2];uint64_t total=0;
    while(in.read(reinterpret_cast<char*>(pair),sizeof pair)){
        ++total;
        if(hasPrefix(pair[0],pair[1],6)){
            printf("six predecessors exist for suffix %llu: %u %u\n",(unsigned long long)total,pair[0],pair[1]);return 0;
        }
    }
    assert(in.eof() && in.gcount()==0);
    printf("no six-step tight predecessor for %llu listed suffix pairs\n",(unsigned long long)total);
}
