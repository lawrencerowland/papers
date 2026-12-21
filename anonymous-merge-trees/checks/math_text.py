"""Add text extraction mappings for two embedded TeX math fonts, retaining
the drawing commands. Run once after Tectonic if preparing this draft.
Takes a fresh build in paper.pdf; writes only that local file.
"""
from pathlib import Path
import fitz,hashlib

root=Path(__file__).resolve().parents[1]
target=root/'paper.pdf'
d=fitz.open(target)
maps={'CMEX10':{0:'(',1:')',12:'|',16:'(',17:')',18:'(',19:')',26:'{',27:'}',82:'∫',90:'∫'},
      'CMSY10':{0:'−',1:'·',2:'×',3:'∗',20:'≤',21:'≥',26:'⊂',33:'→',34:'↑',48:'′',50:'∈',
                54:'\u0338',55:'|',60:'ℜ',72:'H',84:'T',88:'X',89:'Y',92:'∩',98:'⌊',
                99:'⌋',102:'{',103:'}',106:'|',107:'∥',110:'\\'}}
def digest(doc):
    return [hashlib.sha256(page.get_pixmap().samples).digest() for page in doc]
def cmap(fontname,mapping):
    entries='\n'.join('<%02X> <%04X>'%(code,ord(text)) for code,text in mapping.items())
    return f"""/CIDInit /ProcSet findresource begin
12 dict begin
begincmap
/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def
/CMapName /{fontname}ToUCS def
/CMapType 2 def
1 begincodespacerange
<00> <FF>
endcodespacerange
{len(mapping)} beginbfchar
{entries}
endbfchar
endcmap
CMapName currentdict /CMap defineresource pop
end end
""".encode('ascii')
before=digest(d)
fonts={info[0]:info[3].split('+')[-1] for page in d for info in page.get_fonts()}
changed=[]
for ref,name in fonts.items():
    if name not in maps or d.xref_get_key(ref,'ToUnicode')[0]!='null':continue
    new=d.get_new_xref()
    d.update_object(new,"<<>>")
    d.update_stream(new,cmap(name,maps[name]))
    d.xref_set_key(ref,'ToUnicode',f'{new} 0 R')
    changed.append(name)
if changed:
    candidate=d.tobytes(garbage=2,deflate=True)
    d.close()
    with fitz.open(stream=candidate,filetype='pdf') as doc:
        assert digest(doc)==before
        assert not any('\x00' in p.get_text() for p in doc)
    target.write_bytes(candidate)
    print("Added text mappings to",', '.join(sorted(changed))+". Pixel equality checked on all pages.")
else:
    print("No missing TeX font mappings.")
