"""Paced work, Appendices E and F. Index counterfactuals with stated boundaries.
Python 3.9+ standard library. No internet or writes. US dollars in millions.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
import csv
getcontext().prec=36
def read(name):
    with Path(__file__).with_name(name).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))
data=read('cost_versions.csv')
amount={r['version']:D(r['nominal_USD'])/D('1e6') for r in data if r['nominal_USD']}
estimate,plot,building,outcome=(amount[k] for k in ('V05','V07','V08','V09'))
assert [estimate,plot,building,outcome]==list(map(D,['43','14','27.5786108','24.7']))
rows=read('building_indexes.csv')
assert len(rows)==6
print('COST TESTS / 1929 used as a hypothetical price base. Money in millions.')
print('Headline fall required (%)',round((1-outcome/estimate)*100,5))
print('If the site was included and we ignore all other costs, building allowance',estimate-plot)
print('Then the decline needed to reach the court cost (%)',round((1-building/(estimate-plot))*100,5))
print('Do not add lease cancellations or deflate the plot in this illustration.')
expected=[('25.46','26.39'),('25.22','25.38'),('25.14','26.00'),
          ('25.50','27.92'),('24.95','27.58'),('27.69','31.51')]
declines=[];vals=[];office=[]
for i,r in enumerate(rows):
    print(r['index'],r['1929'],r['1930'],r['1931'])
    for j,year in enumerate(['1930','1931']):
        relative_cost=D(r[year])/D(r['1929'])
        fall=100*(1-relative_cost)
        first=outcome/relative_cost
        other=building/relative_cost
        assert round(first,2)==D(expected[i][j])
        assert first<estimate
        declines.append(fall);vals.append(first)
        if i==0:office.append(other)
        if i==1:assert other<estimate-plot
        print(' ',year,'fall (%)',round(fall,4),'24.7 at 1929 level',round(first,5),
              'court structure at 1929 level',round(other,5),
              '29 less last figure',round(estimate-plot-other,5))
assert office[0]<estimate-plot<office[1]
assert round(max(declines),1)==D('21.6') and round(max(vals),2)==D('31.51')
print('Largest fall (%)',round(max(declines),3),'largest comparative amount',round(max(vals),5))
print('Supplementary check for any nonnegative allocation across the two years.')
print('For the office series alone a mix would reach 29 with the following 1931 share of nominal structure cost (%)',
      round((estimate-plot-office[0])/(office[1]-office[0])*100,3))
print('The 1931 average includes months after opening. The weights and price-fixing dates are unknown.')
print('No project-specific real outturn, price saving or residual management effect is identified.')
