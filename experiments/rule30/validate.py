import csv, json, pathlib
rows=list(csv.reader(open('counts.csv')))[1:]
assert len(rows)==96
data=[]
for t,policy,n,seed,*counts in rows:
    t,n,seed=int(t),int(n),int(seed)
    counts=list(map(int,counts))
    assert sum(counts)==n and len(counts)==16
    if policy=='random': data.append(dict(t=t,n=n,seed=seed))
    assert data[-1]['t']==t and data[-1]['n']==n and policy not in data[-1]
    data[-1][policy]=counts
    if policy=='edges': assert sum(counts[k] for k in [5,6,9,10])==n
assert len(data)==32 and all('edges' in d and 'center' in d for d in data)
names=['Always 0','NOR','X AND NOT Y','NOT Y','Y AND NOT X','NOT X','XOR','NAND','AND','XNOR','X','Y implies X','Y','X implies Y','OR','Always 1']
with open('../../docs/shapes.csv','w',newline='') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['generation','axis_policy','trials','seed','shape','truth_00_10_01_11','count','percent','wilson_95_low_pct','wilson_95_high_pct'])
    for row in data:
        n=row['n']
        for policy in ['random','center','edges']:
            for i,k in enumerate(row[policy]):
                p=k/n; z=1.95996398454
                mid=(p+z*z/(2*n))/(1+z*z/n)
                rad=z*(p*(1-p)/n+z*z/(4*n*n))**.5/(1+z*z/n)
                w.writerow([row['t'],policy,n,row['seed'],names[i],format(i,'04b')[::-1],k,round(100*p,6),round(100*max(0,mid-rad),6),round(100*min(1,mid+rad),6)])
page=pathlib.Path('report.in').read_text()
pathlib.Path('../../docs/shapes.html').write_text(page.replace('DATA_HERE',json.dumps(data)).replace('NAMES_HERE',json.dumps(names)))
print(sum(d['n'] for d in data),'rows',len(data),'depths')
for d in data:
    if d['t'] in [1,10,100,1000,10000]:
        print(d['t'],[100*(1-sum(d[p][i] for i in [0,15,5,10,3,12])/d['n']) for p in ['random','center','edges']])
for t in range(1,11):
    hits=0
    for m in range(1<<(2*t-1)):
        a=m*2
        b=a+1
        for _ in range(t):
            a=(a>>2)^((a>>1)|a)
            b=(b>>2)^((b>>1)|b)
        hits+=(a^b)&1
    assert hits==1<<(t-1)
print('Edge probabilities checked exhaustively through t=10')
