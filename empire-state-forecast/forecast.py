"""Recompute the forecast note. Python 3.9+, standard library only.
Run from an extracted copy. No writes or internet access. Use assertions.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
import csv
getcontext().prec=38
root=Path(__file__).resolve().parent
def load(name,*cols):
    with (root/name).open(encoding='utf-8-sig',newline='') as f:
        t=list(csv.DictReader(f))
    assert len(t)==len({r['item'] for r in t})
    return [{r['item']:D(r[c]) for r in t if r[c]} for c in cols]
def pct(x):
    return f'{x*100:.5f}%'
def check_plan(opt):
    p=opt
    assert p['land']+p['building']==p['total']==p['mortgage_1']+p['mortgage_2']+p['preferred']
    assert p['receipts']==p['potential_rent']-p['vacancy']
    assert p['expenses']==p['operating']+p['tax']
    assert p['capital_balance']==p['receipts']-p['expenses']
    assert p['owner_balance']==p['capital_balance']-p['mortgage_1_interest']-p['mortgage_2_interest']-p['sinking_fund']
    assert p['residual_calculated']==p['owner_balance']-p['preferred_dividend']
    print('Site plus proposal',p['total'],'gross after vacancy',pct(p['receipts']/p['total']),
          'net before debt service',pct(p['capital_balance']/p['total']),'preferred residual',p['residual_calculated'])
def check_table(r):
    assert r['total']==r['land']+r['building']+r['charges']
    assert r['net']==r['revenue']-r['expenses']
    print('Total',r['total'],'net',r['net'],'return',pct(r['net']/r['total']),'printed',r['return_printed'])
    if 'gross_area' in r:
        print('  Building dollars per gross square foot',round(r['building']/r['gross_area'],6))

def forecast():
    lo,hi=load('planning_sheet.csv','option55','option80')
    a,b,c=load('table_a2.csv','ESB_A2','CK_A2','CK_table1')
    print('RASKOB / rounded amounts as printed. Lower building then taller building.')
    for p in [lo,hi]:check_plan(p)
    for k in list(lo)[:22]:print(k,'80 less 55',hi[k]-lo[k])
    inc=hi['capital_balance']-lo['capital_balance']
    print('Return on extra investment',pct(inc/(hi['total']-lo['total'])))
    print('Additional mortgage items',inc-(hi['owner_balance']-lo['owner_balance']))
    print('A2 / Empire State, comparison project, then CK facsimile')
    for p in [a,b,c]:check_table(p)
    for k in ('land','building','charges','revenue','expenses','net','total'):
        assert b[k]==c[k]
    assert c['land_interest']+c['building_interest']+c['land_tax']+c['insurance']==c['charges']
    assert c['operating']+c['tax']+c['depreciation']==c['expenses']
    rate=c['charges']/(c['land']+c['building'])
    print('Explicitly land in item C',c['land_interest']+c['land_tax'])
    print('Carrying charges as percent of total BEFORE carrying charges',pct(rate))
    print('Implied amount in A2',round(rate*(a['land']+a['building']),2))
    assert round(rate*(a['land']+a['building']))==a['charges']
    print('CK return if explicit depreciation alone is removed',pct((b['net']+c['depreciation'])/b['total']))
    print('ALTERNATIVES / vary one convention at a time. The second case reproduces 7.9 to one decimal.')
    assert a['land']==hi['land'] and a['revenue']==hi['potential_rent'] and a['expenses']==hi['expenses']
    ref=b['net']/b['total']
    for label,cap,inc in [('A2',a['total'],a['net']),('Keep the added dollars',hi['total']+a['charges'],a['net']),
                          ('Reapply the ratio',hi['total']*(1+rate),a['net']),('At full rent',hi['total'],a['net']),
                          ('As on the sheet',hi['total'],hi['capital_balance'])]:
        print(label,'capital',round(cap,2),'income',inc,'return',pct(inc/cap),'gap to A2 comparison in percentage points',round((ref-inc/cap)*100,5))
    print('Gross required for A2 ratio with full worksheet capital',round(hi['expenses']+hi['total']*a['net']/a['total'],2))
    print('Capital reduction to recover A2 ratio at A2 net income',hi['total']-a['total'])
    assert a['net']/hi['total'] < D('0.09') < a['net']/a['total']
    print('Hypothetical 9% hurdle. A2 clears it. The full worksheet cost even at full rent does not. No historical hurdle is asserted.')
    print('ROUNDING TESTS / 80 storeys')
    debt=hi['mortgage_1']*(hi['first_rate']+hi['sinking_rate'])+hi['mortgage_2']*hi['second_rate']
    pref=hi['preferred']*hi['preference_rate']
    gross=(hi['rentable_area']-hi['additional_area'])*hi['base_rent_rate']+hi['additional_area']*hi['added_rent_rate']
    op=hi['rentable_area']*hi['operating_unit']
    tax=hi['tax_base']*hi['tax_rate']
    net=gross*(1-hi['vacancy_rate'])-op-tax
    print('At exact mortgage rates',debt,'after preference',hi['capital_balance']-debt-pref)
    print('All rates applied. Gross',gross,'operating',op,'tax',tax,'net',net,'after preference',net-debt-pref)
    print('One point of vacancy on the typed rent',hi['potential_rent']/100)
    assert hi['capital_balance']-debt-pref==-5000 and net-debt-pref==1350

if __name__=='__main__':
    forecast()
