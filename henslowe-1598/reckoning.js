/*
 * Shakespeare Scholarship, Essais 6–9, Experiments in AI
 * Run with “node reckoning.js” for totals or “node reckoning.js csv” for data.
 * Dulwich College, MS VII. See the Henslowe–Alleyn Digitisation Project,
 * https://henslowe-alleyn.org.uk/catalogue/mss-7/ and W. W. Greg, ed.,
 * Henslowe’s Diary I (1904), 93–99. These are finding aids, not transcripts.
 * Keep manuscript order, even where dates are anomalous. Money in shillings.
 * Counting rule: take one main debit per entry. Exclude a cancelled charge,
 * retain a charge with a changed description. No balance or split counted twice.
 */
const ShakespeareCredit = (() => {
  'use strict';
  const blocks = [
    // [folio, part of account, [date label, description, shillings, optional key]]
    ['49r', 'October', [
      ['30 July', 'John Day · Conquest of Brute', 40],
      ['8 Aug', 'Pierce of Winchester · part payment', 50],
      ['9 Aug', 'Munday · comedy for court · cancelled', 10, 'munday'],
      ['10 Aug', 'Pierce · final payment', 50],
      ['18 Aug', 'Hot Anger Soon Cold', 120],
      ['19 Aug', 'Chance Medley · 30s + 30s + 25s', 85]
    ]],
    ['49v', 'October', [
      ['21 Aug', 'Downton · suit and gown for Vayvode', 200, 'suit'],
      ['21 Aug', 'Wilson · Catiline', 10],
      ['22 Aug', 'Downton · Vayvode', 46],
      ['24 Aug', 'Downton · Vayvode', 14],
      ['24 Aug', 'Drayton · Chance Medley', 35],
      ['25 Aug', 'Shaw · lace and tailor for Vayvode', 85],
      ['26 Aug', 'Chettle · Catiline', 5],
      ['29 Aug', 'Chettle · Vayvode at Downton’s appointment', 20],
      ['29 Aug', 'Wilson · Catiline at Chettle’s request', 10]
    ]],
    ['50r', 'October', [
      ['30 Aug', 'Worse Afeared than Hurt · title changed', 50],
      ['4 Aug as written', 'Worse Afeared than Hurt · final payment', 50],
      ['8 · Aug struck out', 'Chettle · Brute', 9],
      ['9 Sept', 'Chettle · Brute', 20],
      ['16 Sept', 'Chettle · Brute', 5],
      // “owes us” £8 9s, an intervening balance, is excluded.
      ['19 Sept', 'Company · agreement with Langley', 700, 'agreement'],
      ['23 Sept', 'Company · Pierce · delivered to Downton', 200, 'pierce'],
      ['28 Sept', 'Downton · Pierce', 40]
    ]],
    ['50v', 'October', [
      ['29 Sept', 'Downton · cloak replaced by Pierce in the wording', 240, 'changed'],
      ['29 Sept', 'First Civil Wars of France', 120],
      ['31 Sept as written', 'Chapman · Fount of New Fashions', 60],
      ['28 Sept', 'Jerkin and hose bought from Juby', 80],
      ['1 Oct', 'Woman’s doublet and veil', 20],
      ['3 Oct', 'Rankins · Mulmutius Dunwallow', 60, 'rankins'],
      ['4 Oct', 'Company · rich cloak from Langley', 380, 'rich'],
      ['2 Nov 1597 / 28 Sept 1598', 'Downton · two cloaks accepted into stock', 250, 'pair']
    ]],
    ['50v', 'November', [
      ['8 Oct', 'Downton · First Civil Wars', 120]
    ]],
    ['51r', 'November', [
      ['11 Oct', 'Downton · First Civil Wars', 80],
      ['12 Oct', 'Chapman · Fount', 20],
      ['12 Oct', 'Chettle · Brute', 10],
      ['12 Oct', 'Lace for Pierce', 102],
      ['16 Oct', 'Drayton and Dekker · Conan', 30],
      ['Undated', 'Bradshaw · Conan', 10],
      ['18 Oct', 'Chettle · Brute', 60],
      ['20 Oct', 'Drayton and Dekker · Conan', 80],
      ['22 Oct', 'Chettle · Brute', 50]
    ]],
    ['51v', 'November', [
      ['23 Oct', 'Shaw and Juby · to lend to Chapman', 60],
      ['3 Nov', 'Second Civil Wars', 120],
      ['8 Nov', 'Juby and Downton · Fount', 100],
      ['10 Nov', 'Downton · sackbut', 40],
      ['13 Nov', 'Shaw · women’s clothing and other items for Fount', 140],
      ['14 Nov', 'Downton · Fount', 100],
      ['15 Nov', 'Shaw and Downton · Haslett · cancelled', 20, 'first'],
      ['16 Nov', 'Shaw and Downton · Haslett · cancelled', 20, 'second'],
      // A debit, not an advance of new cash. Exclude the separate margin notes.
      ['4 Nov', 'Cranwigge · company owes Henslowe his share', 40, 'share']
    ]],
    ['52r', 'November', [
      ['18 Nov', 'Shaw · Third Civil Wars', 20],
      ['18 Nov', 'Shaw · mending Robin Hood', 10],
      ['19 Nov', 'Shaw and Juby · Second Civil Wars', 200],
      ['24 Nov', 'Juby · Second Civil Wars', 200]
    ]],
    ['52r', 'Tail', [
      ['25 Nov', 'Chettle · reference to mending Robin Hood for court', 10],
      ['27 Nov', 'Shaw · doublet and hose', 58],
      ['28 Nov', 'Company · cloak and jerkin', 80],
      ['28 Nov', 'Chettle · comedy', 20],
      ['1 Nov as written', 'Shaw · Chapman', 10]
    ]]
  ];
  // N. Carson, A Companion to Henslowe’s Diary, Table IV.13.
  // Week ending, literary advances, production advances. Blank = zero.
  const weeks = [
    ['5 Aug',40,0], ['12 Aug',100,0], ['19 Aug',205,0], ['26 Aug',50,345],
    ['2 Sept',80,0], ['9 Sept',79,0], ['16 Sept',5,0], ['23 Sept',0,900],
    ['30 Sept',120,360], ['7 Oct',120,650]
  ];
  const money = n => (n < 0 ? '−' : '') + [
    Math.abs(n) >= 20 ? '£' + Math.floor(Math.abs(n)/20) : '',
    n % 20 || !n ? Math.abs(n % 20) + 's' : ''
  ].filter(Boolean).join(' ');
  const sum = a => a.reduce((t,n)=>t+n,0);
  const byWeek = sum(weeks.map(([,lit,prod])=>lit+prod));
  const cancelled = ['munday','first','second'];
  const rows = blocks.flatMap(([leaf,period,items])=>items.map(([date,label,s,key])=>
    ({leaf,period,date,label,s,key,excluded:cancelled.includes(key)})));
  const facsimile = leaf => 'https://henslowe-alleyn.org.uk/catalogue/mss-7/' +
    leaf.slice(0,-1).padStart(3,'0') + (leaf.endsWith('r')?'-recto/':'-verso/');
  // Alter one reading at a time. The £3 on 33v is a separate personal loan.
  function audit(choice='book',haslett=0,share=true) {
    const omit = ['suit','pierce','changed','pair','agreement','rich'].includes(choice)
      ? choice : choice === 'swap' ? 'rankins' : '';
    const extra = choice==='swap' || choice==='personal' ? 60 : 0;
    const shillings = rows.map(({key,excluded,s}) => {
      if (key===omit || (key==='share' && !share)) return 0;
      if (key==='munday' && choice==='restore') return s;
      if (key==='first' && haslett>=1 || key==='second' && haslett>=2) return s;
      return excluded ? 0 : s;
    });
    const blockTotals = blocks.map(([leaf,period])=>sum(rows.map((r,i)=>
      r.leaf===leaf && r.period===period ? shillings[i] : 0)));
    const october = sum(blockTotals.slice(0,4)) + extra;
    const interim = sum(blockTotals.slice(4,8));
    const tail = blockTotals[8];
    return {october,interim,tail,november:interim+tail,extra,blockTotals,shillings};
  }
  const cobler = leaf => leaf==='37r' ? 23 : 21;
  // Compare the seller’s receipt on 131r with the two successive lines on 52r.
  const receipt = ['28 Nov','58s','Doublet and round hose','Cloth of gold','Thick black silk lace','Witness'];
  function purchase(day) {
    const line = blocks[8][2][day==='27'?1:2];
    const detail = day==='27'
      ? ['Doublet and hose','Cloth of gold','Thick black silk lace','Receives the advance']
      : ['Cloak and jerkin','Velvet','Bugles and silver lace','Unnamed'];
    return [line[0],line[2]%20?line[2]+'s':money(line[2]),...detail];
  }
  const play = {earlier:65,final:44,requested:55,reserved:11,agreed:120};
  const porter = [
    ['54v','7 April','20s','Downton directs the loan'],
    ['62r','7 April','20s','Porter acknowledges it'],
    ['30r','16 April','12d','A small loan marked paid'],
    ['229v','16 April','£10','Forfeit if 25s goes unpaid']
  ];
  function csv() {
    const q = t=>'"'+String(t).replaceAll('"','""')+'"';
    return [['folio','block','date_label','entry','shillings','counted_shillings','image'],
      ...rows.map(r=>[r.leaf,r.period,r.date,r.label,r.s,r.excluded?0:r.s,facsimile(r.leaf)])]
      .map(line=>line.map(q).join(',')).join('\r\n');
  }
  return {rows,blocks,weeks,byWeek,audit,facsimile,cobler,receipt,purchase,play,porter,money,csv};
})();
if (typeof module!=='undefined') {
  module.exports = ShakespeareCredit;
  if (require.main === module) {
    const {csv,audit,money,byWeek} = ShakespeareCredit;
    if (process.argv[2]==='csv') console.log(csv());
    else {
      console.log('October by folio', audit().blockTotals.slice(0,4).map(money).join(' + '),
        '=', money(audit().october), '· by week', money(byWeek));
      for (const n of [0,1,2]) {
        const a = audit('book',n);
        console.log('Haslett entries', n, '· to 24 November', money(a.interim),
          '· five more charges', money(a.tail), '· foot of 52r', money(a.november));
      }
    }
  }
}
