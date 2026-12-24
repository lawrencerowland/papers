section \<open>Exactly what a successful filter is equivalent to\<close>
theory Colour_Filter imports Filter_Colour
begin

lemma allowed_record:
  assumes t: "rooted(T,r,d,J)" and s: "splitting(T,r,W,J)"
    and n: "n\<in>nat" and p: "p\<in>records(T,r,d,J)" and q: "q\<in>records(T,r,d,J)"
    and a: "p\<subseteq>W" and b: "q\<subseteq>W"
  shows "\<exists>z\<in>records(T,r,d,J). p\<subseteq>z \<and> q\<subseteq>z \<and> z\<subseteq>W \<and> tall(r,z,n,d)"
proof -
  have f: "p\<union>q\<in>Fin(tokens(T,r))"
    by (rule Fin_UnI[OF conjunct1[OF graphD[OF record_palette[OF p]]] conjunct1[OF graphD[OF record_palette[OF q]]]])
  have u: "p\<union>q\<subseteq>W" using a b by blast
  have v: "consistent_bits(p\<union>q)" using s u unfolding splitting_def consistent_bits_def by blast
  have g: "p\<union>q\<in>palettes(T,r)" using f v unfolding palettes_def by simp
  have h: "ancestors(T,seen(r,p\<union>q),J)"
    using record_closed[OF p] record_closed[OF q] unfolding seen_join ancestors_def by blast
  obtain z where z: "z\<in>records(T,r,d,J)" "p\<union>q\<subseteq>z" "z\<subseteq>W" "tall(r,z,n,d)"
    using finish_colouring[OF t split_supply[OF s] n g h u] by blast
  show ?thesis by (rule bexI[OF _ z(1)], use z in blast)
qed

theorem height_filter_iff:
  assumes t: "rooted(T,r,d,J)"
  shows "(\<exists>F. directed_in(records(T,r,d,J),F) \<and> up_closed(records(T,r,d,J),F) \<and> meets_heights(F,r,d))
    \<longleftrightarrow> (\<exists>W. splitting(T,r,W,J))"
proof
  let ?P = "records(T,r,d,J)"
  assume "\<exists>F. directed_in(?P,F) \<and> up_closed(?P,F) \<and> meets_heights(F,r,d)"
  then obtain F where f: "directed_in(?P,F)" "meets_heights(F,r,d)" by blast
  show "\<exists>W. splitting(T,r,W,J)" by (rule exI[where x="\<Union>F"], rule filter_splits[OF t f])
next
  let ?P = "records(T,r,d,J)"
  assume "\<exists>W. splitting(T,r,W,J)"
  then obtain W where s: "splitting(T,r,W,J)" by blast
  let ?F = "{p\<in>?P. p\<subseteq>W}"
  have r: "0\<in>?P" by (rule root_record[OF t])
  have e: "0\<subseteq>W" by simp
  have b: "0\<in>?F" using r by simp
  have m: "meets_heights(?F,r,d)"
  proof (unfold meets_heights_def, rule ballI)
    fix n assume n: "n\<in>nat"
    obtain v where v: "v\<in>?P" "v\<subseteq>W" "tall(r,v,n,d)" using allowed_record[OF t s n r r e e] by blast
    show "\<exists>p\<in>?F. tall(r,p,n,d)" by (rule bexI[where x=v], use v in auto)
  qed
  have u: "up_closed(?P,?F)" unfolding up_closed_def by blast
  have l: "\<forall>p\<in>?F. \<forall>q\<in>?F. \<exists>v\<in>?F. p\<subseteq>v \<and> q\<subseteq>v"
  proof (intro ballI)
    fix p q assume p: "p\<in>?F" and q: "q\<in>?F"
    have a: "p\<in>?P" "q\<in>?P" "p\<subseteq>W" "q\<subseteq>W" using p q by auto
    obtain v where v: "v\<in>?P" "p\<subseteq>v" "q\<subseteq>v" "v\<subseteq>W" using allowed_record[OF t s nat_0I a] by blast
    show "\<exists>v\<in>?F. p\<subseteq>v \<and> q\<subseteq>v" by (rule bexI[where x=v], use v in auto)
  qed
  have f: "directed_in(?P,?F)" using b l unfolding directed_in_def by blast
  show "\<exists>F. directed_in(?P,F) \<and> up_closed(?P,F) \<and> meets_heights(F,r,d)"
    by (rule exI[where x="?F"], rule conjI[OF f conjI[OF u m]])
qed

end
