"""Inspect the first stages by literal string operations, independently of Lean.
No external libraries, downloads or generated proof terms.
"""
from itertools import product

def invert(x):
    return x.translate(str.maketrans('01','10'))

def advance(w):
    n=len(w)
    v=w*(2*n)+(w+'0')*(2*n)+w
    return v+invert(v)

def verify(ok, what):
    if not ok:
        raise ValueError(what)

def main():
    w=['0']
    for _ in range(3):
        w.append(advance(w[-1]))
    print("Block lengths:", [len(x) for x in w])
    verify(w[1]=='00000001111111','first word')
    verify(len(w[2])==1652,'second length')
    verify(len(w[3])==8*1652**2+6*1652,'third length')
    for u,v in zip(w,w[1:]):
        l=len(u)
        verify(v.startswith(u) and len(v)==8*l*l+6*l,'nesting')
        verify(invert(v[:len(v)//2])==v[len(v)//2:],'second half')
        d=2*l*l+l
        for r in range(2*l+1):
            p=r*l
            q=p+2*l*l+r
            verify(v[p:p+l]==v[q:q+l]==u,'two full copies')
        # Read the actual letters at all pairs of offsets, not just their starts.
        bad=0
        for a,b in product(range(l),repeat=2):
            pos=(l+a-b)*l+a
            verify(v[pos]==u[a] and v[pos+d]==u[b],'common delay')
            wrong=(l-a+b)*l+a
            if v[wrong+d]!=u[b]:
                bad+=1
        if l>1:
            verify(bad>0,'the reversed sign mutation went undetected')
        print(f"length {l}: checked {l*l} pairs, delay {d}; reversed offsets failed {bad} times")
    for i in range(2):
        u,v=w[i:i+2]
        l=len(u)
        # All starts of a length-l window touching the join, independent of
        # how many previous repeats occur before the final intact copy.
        for t in range(l):
            verify((u+v)[t:t+l] in v,'join window')
        # Inspect all two-block windows of both signs, with arbitrary
        # intervening bit or no bit. Enough surrounding material at both ends.
        windows=set()
        for a,b,c in product((v,invert(v)),('', '0','1'),(v,invert(v))):
            x=a+b+c
            for t in range(len(x)-2*len(v)+1):
                windows.add(x[t:t+2*len(v)])
        for x in windows:
            for word in (u,invert(u)):
                for residue in range(l):
                    verify(any(x[j:j+l]==word for j in range(residue,len(x)-l+1,l)),
                           'missing alignment')
        print(f"length {l}: {l} join starts, {len(windows)} distinct windows, both signs, every residue")
    # Slide across every length-2|W2| window in W3, checking alignment of W1.
    # Maintain the most recent start of each sign and residue.
    n=len(w[1])
    m=2*len(w[2])
    text=w[3]
    done=0
    for word in (w[1],invert(w[1])):
        start=-1
        end=len(text)-m
        covered=[-m]*n
        while True:
            start=text.find(word,start+1)
            if start<0:
                break
            idx=start%n
            # The next possible window start after the last end covered.
            if covered[idx] < end:
                verify(max(0,covered[idx]+1) >= start+n-m,'alignment skipped a window')
            covered[idx]=start
        verify(min(covered)>=end,'last windows')
        done+=end+1
    print(f"Sliding windows in W3: {done} signed cases, all 14 residues")
    print("Finite checks passed. These are sanity tests, not a proof of the infinite claims.")

if __name__=='__main__':
    main()
