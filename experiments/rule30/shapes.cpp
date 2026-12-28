// C++17. All four truth-table corners use the same random background.
// The first (low) bit is the leftmost input. No periodic boundary.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
#include <stdexcept>
using Word = std::uint64_t;
using Row = std::vector<Word>;
using Counts = std::array<int,16>;

static int pick(std::mt19937_64& rng,Word n) {
    Word v;
    do { v=rng(); } while(v < -n % n);
    return int(v%n);
}
static void set(Row& a,int i,int v) {
    Word mask=Word(1)<<(i%64);
    if(v) a[i/64]|=mask; else a[i/64]&=~mask;
}
static int shape(const Row& bits, Row& a,int t,int x,int y) {
    int result=0;
    for(int k=0;k<4;++k) {
        a=bits;
        set(a,x,k&1); set(a,y,k>>1);
        for(int width=2*t-1;width>0;width-=2) {
            const int n=(width+63)/64;
            for(int j=0;j<n;j++) {
                Word v=a[j],w=a[j+1];
                a[j]=v^((v>>1)|(v>>2)|(w<<63)|(w<<62));
            }
        }
        result |= int(a[0]&1)<<k;
    }
    return result;
}
static int scalar(const Row& bits,int t,int x,int y) {
    int result=0;
    std::vector<int> a(2*t+1);
    for(int k=0;k<4;k++) {
        for(int i=0;i<=2*t;i++)a[i]=(bits[i/64]>>(i%64))&1;
        a[x]=k&1; a[y]=k>>1;
        for(int width=2*t-1;width>0;width-=2)
            for(int i=0;i<width;i++)
                a[i]=a[i]^(a[i+1]|a[i+2]);
        result|=a[0]<<k;
    }
    return result;
}
int main(){
    std::cout<<"generation,axes,trials,seed";
    for(int k=0;k<16;++k)std::cout<<",s"<<k;
    std::cout<<std::endl;
    for(int t:{1,2,3,4,5,6,7,8,9,10,12,16,20,25,32,40,50,64,80,100,128,160,200,250,320,400,500,750,1000,2000,5000,10000}){
        const int trials=t<=100?100000:t<=250?50000:t<=500?25000:t<=1000?25000:t<=2000?15000:t<=5000?10000:5000;
        const int n=2*t+1;
        const Word seed=30000000+t;
        std::mt19937_64 rng(seed);
        std::array<Counts,3> freq{};
        Row bits((n+63)/64+1),tmp(bits.size());
        for(int it=0;it<trials;it++){
            for(auto& word:bits)word=rng();
            int i=pick(rng,n),j=pick(rng,n-1);
            if(j>=i)j++;
            if(j<i)std::swap(i,j);
            const int xs[]={i,t,0},ys[]={j,t+1,2*t};
            for(int p=0;p<3;p++){
                int h=shape(bits,tmp,t,xs[p],ys[p]);
                if((it<10&&t<=320)||(it==0&&t<=1000)){
                    if(h!=scalar(bits,t,xs[p],ys[p]))throw std::logic_error("reference mismatch");
                }
                if(p==2&&h!=5&&h!=6&&h!=9&&h!=10)throw std::logic_error("leftmost input must flip output");
                freq[p][h]++;
            }
        }
        const char* policies[]={"random","center","edges"};
        for(int p=0;p<3;p++){
            std::cout<<t<<','<<policies[p]<<','<<trials<<','<<seed;
            for(int count:freq[p])std::cout<<','<<count;
            std::cout<<std::endl;
        }
    }
}
