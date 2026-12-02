"""Display all five source items in order from arXiv v1 HTML (one fetch, or pass a local HTML path).

Preserve the source wording; display the author's TeX alttext in place of MathML.
No excerpts are written into the literature store.
"""
from html.parser import HTMLParser
from pathlib import Path
import sys
from urllib.request import urlopen

class Questions(HTMLParser):
    def __init__(self):
        super().__init__()
        self.current=None
        self.math=False
        self.items={}
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        key=a.get('id','')
        if tag=='li' and key in {f'S10.I1.i{i}' for i in range(1,6)}:
            self.current=key
            self.items[key]=[]
        if self.current and tag=='math':
            self.math=True
            self.items[self.current].append(a['alttext'])
    def handle_endtag(self,tag):
        if tag=='math':self.math=False
        if tag=='li':self.current=None
    def handle_data(self,data):
        if self.current and not self.math:self.items[self.current].append(data)
if __name__=='__main__':
    parser=Questions()
    if len(sys.argv)>1:html=Path(sys.argv[1]).read_text()
    else:
        with urlopen('https://arxiv.org/html/2611.13226v1',timeout=25) as page:
            html=page.read().decode()
    parser.feed(html)
    assert len(parser.items)==5
    for chunks in parser.items.values():print(' '.join(''.join(chunks).split()))
