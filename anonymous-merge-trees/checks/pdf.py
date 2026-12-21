"""Check the supplied PDF, destinations, links and source references."""
from pathlib import Path
from urllib.parse import urlsplit
import re
import fitz

BASE=Path(__file__).resolve().parents[1]
source=(BASE/'paper.tex').read_text(encoding='utf-8')
file=BASE/'paper.pdf'
references=re.findall(r'\\bib\{(\d+)\} (.*)',source)
assert [int(n) for n,s in references]==list(range(1,20))
assert all(r'\href{' in s for n,s in references)
assert {int(n) for n in re.findall(r'\\cit\{(\d+)\}',source)}==set(range(1,20))
assert source.count(r'\includegraphics')==5
all_urls=set(s.replace(r'\#','#') for s in re.findall(r'\\href\{([^}]+)\}',source))
toc=re.findall(r'\\pagepart\{[^}]+\}\{([^}]+)\}\{([^}]+)\}',source)
targets={'go'+key:i+1 for i,(title,key) in enumerate(toc)}
for key,label in re.findall(r'\\(?:refsec|refsecs|jump)\{(\w+)\}\{([^}]+)\}',source):
    token=label.replace(r'\S','').split('--')[0]
    assert toc[targets['go'+key]-1][0].startswith(token+r'\quad'),(key,label)
d=fitz.open(file)
assert not d.is_repaired and not d.is_encrypted
assert len(d)==32==len(d.get_toc())
assert [a[2] for a in d.get_toc()]==list(range(1,33))
names=d.resolve_names()
assert all(names[k]['page']==v for k,v in targets.items())
count=0;found=set();urls=set();last=0
for p in d:
    s=p.get_text()
    assert 'DRAFT 1' in s and 'NOT PEER REVIEWED' in s
    if p.number==0: assert 'NOT REVIEWED' in s and 'GPT-6' in s
    assert len(s)>1100 and s.strip().endswith(str(p.number+1))
    assert '\ufffd' not in s and '\x00' not in s
    for blk in p.get_text("blocks"):
        assert 68<blk[0]<blk[2]<528,(p.number,blk[:4])
        if 60<blk[1]<790:
            last=max(last,blk[3])
            assert blk[3]<780,(p.number,blk[:4])
    pix=p.get_pixmap(matrix=fitz.Matrix(.75,.75))
    assert pix.width>430 and pix.height>600
    for a in p.get_links():
        if a.get('uri'):
            url=a['uri']
            assert urlsplit(url).scheme=="https"
            urls.add(url)
            continue
        name=a.get('nameddest')
        assert name in names and 0<=a['page']<len(d)
        assert names[name]['page']==a['page']
        if name.startswith('src'):found.add(int(name[3:]))
        count+=1
assert set(range(1,20))==found
assert urls==all_urls
print(len(d),"pages rendered,",len(d.get_toc()),"bookmarks,",count,"internal links resolved.")
print(len(found),"references have destinations and linked titles,",len(urls),"web targets agree with source.")
print("Last body baseline box ends at %.1f points. Status label present on all pages."%last)
print("These are file integrity checks. Web targets are compared as URLs without a live network test.")
