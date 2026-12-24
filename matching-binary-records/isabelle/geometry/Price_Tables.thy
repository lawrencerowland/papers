theory Price_Tables
  imports Switch_Bounds
begin

section \<open>A countable table at each parameter\<close>

type_synonym packet = "place fset"
type_synonym dial = "unit + (unit + (letters + bool list list))"

abbreviation mass_dial :: dial where "mass_dial \<equiv> Inl ()"
abbreviation bill_dial :: dial where "bill_dial \<equiv> Inr (Inl ())"
abbreviation node_dial :: "letters \<Rightarrow> dial" where "node_dial L \<equiv> Inr (Inr (Inl L))"
abbreviation cut_dial :: "bool list list \<Rightarrow> dial" where "cut_dial L \<equiv> Inr (Inr (Inr L))"

definition bit_price :: "bool \<Rightarrow> real" where "bit_price b = (if b then 1 else 0)"

definition tariff :: "nat \<Rightarrow> place \<Rightarrow> real" where "tariff n i = rate n (decode n i)"

lemma tariff_nn: "0 \<le> tariff n i" by (simp add: tariff_def rate_def)

definition crosses_cut :: "nat \<Rightarrow> vertex set \<Rightarrow> place \<Rightarrow> bool" where
  "crosses_cut n C i = ((front n (source (decode n i)) \<in> C) \<noteq> (front n (target (decode n i)) \<in> C))"

definition consistent_at :: "nat \<Rightarrow> place set \<Rightarrow> place set \<Rightarrow> ticket \<Rightarrow> bool" where
  "consistent_at n U V t =
    (parity_of U (\<lambda>i. decode n i = t) \<noteq> parity_of V (\<lambda>j. front n (decode (Suc n) j) = t))"

fun meter :: "nat \<Rightarrow> vertex \<Rightarrow> nat \<Rightarrow> place set \<Rightarrow> place set \<Rightarrow> dial \<Rightarrow> real" where
  "meter k x n U V (Inl ()) = min 1 (real (card U) / real k)"
| "meter k x n U V (Inr (Inl ())) = min 1 (sum (tariff n) U)"
| "meter k x n U V (Inr (Inr (Inl L))) = bit_price (consistent_at n U V (decode n (L,0)))"
| "meter k x n U V (Inr (Inr (Inr L))) =
      bit_price (parity_of U (crosses_cut n (cut_set n L)) \<noteq> (front n x \<in> cut_set n L))"

definition entries :: "ticket set \<Rightarrow> nat \<Rightarrow> packet \<Rightarrow> place set" where
  "entries F n p = fset p \<inter> places F n"

lemma fin_entries [simp]: "finite (entries F n p)" by (simp add: entries_def)

lemma selected: "i \<in> entries F n p \<Longrightarrow> decode n i \<in> front n ` F"
  by (rule places_legal) (auto simp: entries_def)

lemma empty_entries [simp]: "entries F n bot = {}" by (simp add: entries_def)

lemma add_entry:
  assumes i: "i \<in> places F n"
  shows "entries F n (toggle i p) = changes (entries F n p) {i}"
  using i unfolding entries_def by auto

definition report :: "ticket set \<Rightarrow> nat \<Rightarrow> vertex \<Rightarrow> packet labels" where
  "report F k x xs i =
    (if length xs < 2 then 0 else
     (let n = length xs - 2
      in meter k x n (entries F n (xs!n)) (entries F (Suc n) (xs!Suc n)) (from_nat i)))"

lemma report_at:
  assumes len: "length xs = n+2"
  shows "report F k x xs i =
    meter k x n (entries F n (xs!n)) (entries F (Suc n) (xs!Suc n)) (from_nat i)"
  by (simp add: report_def len Let_def)

lemma report_branch:
  "report F k x (map H [0..<n+2]) (to_nat D) =
    meter k x n (entries F n (H n)) (entries F (Suc n) (H (Suc n))) D"
  by (subst report_at[where n=n]) (simp_all add: nth_append)

lemma dial_cases:
  fixes i :: dial
  obtains "i = mass_dial" | "i = bill_dial" | L where "i = node_dial L" | C where "i = cut_dial C"
  by (cases i) (auto, metis sum.exhaust unit.exhaust)

lemma meter_bounds:
  "0 \<le> meter k x n U V i \<and> meter k x n U V i \<le> 1"
proof -
  have nonneg: "0 \<le> sum (tariff n) U" by (rule sum_nonneg) (simp add: tariff_nn)
  show ?thesis by (cases i rule: dial_cases)
    (auto simp: bit_price_def nonneg)
qed

lemma report_bounds: "readings (report F k x)"
  unfolding readings_def report_def Let_def using meter_bounds by (auto split: if_splits)

end
