// Exact conditional moments by bit-sliced enumeration. The axis cells are
// overwritten. The leftmost bit may be fixed since it complements every corner.
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <algorithm>
using W = std::uint64_t;
constexpr int limit = 17;
using Words = std::array<W, 2*limit+1>;
static W corner(Words a, int t, W x, W y) {
    a[t]=x;
    a[t+1]=y;
    for (int n=2*t-1; n>0; n-=2)
        for (int i=0; i<n; ++i) a[i]^=a[i+1]|a[i+2];
    return a[0];
}
int main() {
    std::cout << "depth,shared_collision,energy,max_left_bound,worst_conditional_bias,collision_numerator,denominator,n0,n1,n2,n3,n4,n5,n6,n7,fixed_num,fixed_den,zero_right_num,zero_right_den\n";
    for(int t=1;t<=limit;++t) {
        const int size=1<<(t-1);
        std::array<W,8> freq{};
        W collision=0, largest=0, fixed=0, zeroRight=0;
        const int prefix=std::max(1,size/4);
        std::array<W,8> totals{};
        Words row{};
        for(int i=1;i<=std::min(t-1,6);++i)
            for(int j=0;j<64;j++) row[i]|=W((j>>(i-1))&1)<<j;
        for(int r=0;r<size;++r) {
            for(int i=0;i<t-1;++i) row[t+2+i]=W(0)-W((r>>i)&1);
            std::array<int,8> counts{};
            for(int l=0;l<size;l+=64) {
                for(int i=7;i<t;++i) row[i]=W(0)-W((l>>(i-1))&1);
                W a=corner(row,t,0,0), b=corner(row,t,~W(0),0)^a;
                W c=corner(row,t,0,~W(0))^a, d=corner(row,t,~W(0),~W(0))^a;
                const W valid=size<64?(W(1)<<size)-1:~W(0);
                for(int k=0;k<8;++k)
                    counts[k]+=__builtin_popcountll(valid & (k&1?b:~b) & (k&2?c:~c) & (k&4?d:~d));
            }
            for(int k=0;k<8;k++) freq[k]+=counts[k];
            W hits=0;
            for(int k=0;k<8;k++) hits+=W(counts[k])*counts[k];
            collision+=hits;
            // The rightmost inputs are the high bits of r.
            if(r<prefix) fixed+=hits;
            if(!r) zeroRight=hits;
            for(int m=1;m<8;m++) {
                int signedSum=0;
                for(int k=0;k<8;k++)
                    signedSum+=(__builtin_parity(m&k)?-1:1)*counts[k];
                W mag=std::abs(signedSum);
                totals[m]+=mag;
                largest=std::max(largest,mag);
            }
        }
        W denominator=W(size)*size*size;
        double p=double(collision)/denominator;
        std::cout<<std::setprecision(14)<<t<<','<<p<<','<<8*p-1<<','
                 <<double(*std::max_element(totals.begin(),totals.end()))/size/size<<','
                 <<double(largest)/size<<','<<collision<<','<<denominator;
        for(W f:freq) std::cout<<','<<f;
        std::cout<<','<<fixed<<','<<W(prefix)*size*size
                 <<','<<zeroRight<<','<<W(size)*size<<std::endl;
    }
}
