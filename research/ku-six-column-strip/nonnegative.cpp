#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <unordered_map>
#include <vector>
using namespace std;
using State=uint32_t;
const State fiveRows=(1u<<30)-1;
array<array<vector<int>,64>,5> choices;
unordered_map<State,unsigned short> best;
deque<pair<State,int>> jobs;
int highest=0,rowScore=1,extraCost=7;
int required(State state){
    int once=0,twice=0,up=0,down=0;
    for(int i=1;i<=5;i++){
        int m=state&63; state>>=6;
        twice|=once&m; once|=m;
        up+=(m>>(5-i))&1; down+=(m>>i)&1;
    }
    if(once!=63 || !up || !down) return 64;
    return (63^twice) | (up==1?32:0) | (down==1?1:0);
}
void offer(State state,int credit){
    if(credit<=0) return;
    if(credit>highest){highest=credit; printf("credit %d, stored %zu\n",credit,best.size());fflush(stdout);}
    if(credit>=15*rowScore){printf("threshold, inconclusive\n");exit(2);}
    if(required(state)==64) return;
    auto [it,fresh]=best.emplace(state,credit);
    if(!fresh && it->second>=credit) return;
    it->second=credit;
    jobs.emplace_back(state,credit);
}
void seeds(int j,int seen,int twice,State state){
    if(j==6){offer(state,6*rowScore+1);return;}
    int force=j==5?required(state):0;
    if(force==64)return;
    for(auto row:choices[0][force]){
        if(row&twice)continue;
        seeds(j+1,seen|row,twice|(seen&row),((state<<6)|row)&fiveRows);
    }
}
int main(int argc,char**argv){if(argc>=3){rowScore=atoi(argv[1]);extraCost=atoi(argv[2]);}
    for(int m=0;m<64;m++){
        int e=__builtin_popcount(m)-2;
        if(e>=0) for(int f=0;f<64;f++)if((m&f)==f)choices[e][f].push_back(m);
    }
    seeds(0,0,0,0);
    while(!jobs.empty()){
        auto [state,credit]=jobs.front();jobs.pop_front();
        if(best.at(state)!=credit)continue;
        int force=required(state);
        for(int e=0;e<=4 && credit+rowScore-extraCost*e>0;e++)for(auto row:choices[e][force])
            offer(((state<<6)|row)&fiveRows,credit+rowScore-extraCost*e);
    }
    printf("exhausted %zu states. maximum credit %d\n",best.size(),highest); if(argc==4){FILE* file=fopen(argv[3],"w");for(auto [state,value]:best)fprintf(file,"%u %u\n",state,(unsigned)value);fclose(file);}
}
