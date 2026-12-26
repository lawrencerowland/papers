theory Off_Diagonal
  imports Following
begin

section \<open>The route is allowed to see all the movement letters\<close>

lemma crossing_time:
  assumes depth: "n \<le> length v" and k: "k < length (reduced (take n v))"
  obtains h where "h<n" "v!h \<noteq> None"
    "arrival (advance (reduced (take n v))) 0 (take h v) = k"
proof -
  let ?x = "reduced (take n v)"
  have "k < arrival (advance ?x) 0 (take n v)" by (simp add: read_word k)
  from crossing[OF le0 this]
  obtain u j w where a: "take n v = u @ Some j # w" and r: "arrival (advance ?x) 0 u=k"
    by auto
  let ?h = "length u"
  have h: "?h<n" using arg_cong[OF a, where f=length] depth by simp
  have "v! ?h = (take n v)! ?h" by (simp add: h)
  also have "\<dots> = Some j" by (simp only: a nth_append_length)
  finally have nothold: "v! ?h \<noteq> None" by simp
  have "take ?h v = take ?h (take n v)" using h by simp
  also have "\<dots> = u" by (subst a) simp
  finally show thesis by (intro that[OF h nothold]) (simp add: r)
qed

definition mark :: "'x set \<Rightarrow> 'x \<Rightarrow> real" where
  "mark S x = (if x\<in>S then 1 else 0)"

context rails
begin

definition diff where
  "diff e S = mark S (site e 0 False) - mark S (site e 0 True)"

abbreviation start_set where
  "start_set i F w \<equiv> inv (endpoint (images G) i w) F"

lemma diff_square: "diff e S ^2 \<le> 1"
  by (auto simp: diff_def mark_def)

lemma sign_flip:
  assumes e: "e\<in>E" and i: "tone e=i"
    and at: "h < length w"
    and moving: "component i (trajectory w) ! h \<noteq> None"
    and slot: "arrival (advance (line e)) 0 (take h (component i (trajectory w))) = k"
  shows "diff e (start_set i F (toggle h i m w)) =
      (if code e k = m then - diff e (start_set i F w) else diff e (start_set i F w))"
proof -
  note p = trace_toggle[OF e i le0 at moving slot, where m=m]
  show ?thesis
    by (cases "code e k=m") (simp_all only: diff_def mark_def pull_member p, simp_all)
qed

lemma pair_zero:
  assumes nz: "length z = Suc n" and fast: "\<not>slow i n z"
    and e: "e\<in>E" "tone e=i" "past e = take n (component i z)"
    and f: "f\<in>E" "tone f=i" "past f = take n (component i z)"
    and sep: "\<exists>k<cells n. code e k \<noteq> code f k"
  shows "(\<Sum>w\<in>scripts z. Q w * (diff e (start_set i F w) * diff f (start_set i F w))) = 0"
proof -
  obtain k where k: "k<cells n" and sep: "code e k \<noteq> code f k" using sep by auto
  let ?v = "component i z"
  have len: "n\<le>length ?v" by (simp add: nz)
  have lt: "k < length (reduced (take n ?v))" using k fast unfolding slow_def by simp
  obtain h where a: "h<n" "component i z!h\<noteq>None"
    "arrival (advance (reduced (take n ?v))) 0 (take h ?v) = k"
    by (rule crossing_time[OF len lt]) (rule that, assumption+)
  show ?thesis
  proof (rule toggle_sum[where h=h and i=i and m="code e k"])
    fix w::"'a script"
    assume w: "w\<in>scripts z"
    have z: "trajectory w = z" using w by simp
    have hw: "h < length w" using scripts_length[OF w] a(1) nz by simp
    have m: "component i (trajectory w)!h \<noteq> None" using z a(2) by simp
    have ee: "arrival (advance (line e)) 0 (take h (component i (trajectory w)))=k"
      by (simp only: z e(3) a(3))
    have ff: "arrival (advance (line f)) 0 (take h (component i (trajectory w)))=k"
      by (simp only: z f(3) a(3))
    show "diff e (start_set i F (toggle h i (code e k) w)) * diff f (start_set i F (toggle h i (code e k) w))
        = - (diff e (start_set i F w) * diff f (start_set i F w))"
      by (simp add: sign_flip[OF e(1,2) hw m ee] sign_flip[OF f(1,2) hw m ff] sep[symmetric])
  qed
qed

end

end
