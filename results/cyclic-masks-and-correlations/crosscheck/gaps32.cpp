// Group clockwise gap compositions by the complete unordered distance vector.
// Run one weight at a time. Peak below 1 GB. C++20.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
int weight;
std::array<int,17> gaps{}, sites{};
using Profile = std::array<unsigned char,16>;
std::vector<Profile> profiles;
void emit() {
    for (int sign : {-1,1}) for (int start=0; start<weight; ++start) {
        for (int i=0; i<weight; ++i) {
            int other=gaps[(weight+start+sign*i)%weight];
            if (other>gaps[i]) return;
            if (other<gaps[i]) break;
        }
    }
    Profile counts{};
    for (int i=0; i<weight; ++i) {
        if (i) sites[i]=sites[i-1]+gaps[i-1];
        for (int j=0; j<i; ++j) {
            int diff=sites[i]-sites[j];
            ++counts[std::min(diff,32-diff)-1];
        }
    }
    profiles.push_back(counts);
}
void compose(int next,int remaining) {
    if (next==weight) { if (!remaining) emit(); return; }
    int cap=next ? gaps[0] : 32;
    int slots=weight-next-1;
    for (int g=std::max(1,remaining-slots*cap); g<=std::min(cap,remaining-slots); ++g) {
        gaps[next]=g;
        compose(next+1,remaining-g);
    }
}
int main(int argc,char **argv) {
    if (argc!=2) return 2;
    weight=std::atoi(argv[1]);
    if (weight<0 || weight>16) return 2;
    if (weight) compose(0,32); else profiles.emplace_back();
    std::sort(profiles.begin(),profiles.end());
    std::map<size_t,size_t> histogram;
    for (size_t i=0; i<profiles.size();) {
        size_t j=i+1;
        while(j<profiles.size() && profiles[i]==profiles[j]) ++j;
        ++histogram[j-i];
        i=j;
    }
    for(auto [size,count]:histogram) std::cout<<weight<<" "<<size<<" "<<count<<"\n";
}
