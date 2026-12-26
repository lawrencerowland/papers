theory Six_Base
  imports "Cubic_Samples.Check_Conclusions"
begin

section \<open>The cubic grid and partial matchings along its axes\<close>

datatype ax = Ax | Ay | Az

fun next_ax :: "ax \<Rightarrow> ax" where
  "next_ax Ax = Ay"
| "next_ax Ay = Az"
| "next_ax Az = Ax"

instance ax :: finite
proof
  have ax3: "(UNIV::ax set) = {Ax,Ay,Az}" by (auto, case_tac x) auto
  show "finite (UNIV::ax set)" by (subst ax3) simp
qed

type_synonym grid = "ax \<Rightarrow> int"
type_synonym gm = "grid \<Rightarrow> grid"
type_synonym cell = "grid \<times> (ax \<Rightarrow> bool)"

definition stride :: "ax \<Rightarrow> int \<Rightarrow> grid \<Rightarrow> grid" where
  "stride i r x = x(i := x i + r)"

definition oct :: "grid set" where "oct = {x. \<forall>i. 0 \<le> x i}"

definition spaced :: "ax \<Rightarrow> grid set \<Rightarrow> bool" where
  "spaced i U \<longleftrightarrow> (\<forall>x\<in>U. stride i 1 x \<notin> U)"

definition flip_edges :: "ax \<Rightarrow> grid set \<Rightarrow> gm" where
  "flip_edges i U x = (if x\<in>U then stride i 1 x else
                        if stride i (-1) x \<in> U then stride i (-1) x else x)"

definition hops :: "(ax \<times> grid set) set \<Rightarrow> gm set" where
  "hops L = (\<lambda>(i,U). flip_edges i U) ` L"

definition family :: "(ax \<times> grid set) set \<Rightarrow> bool" where
  "family L \<longleftrightarrow> finite L \<and> (\<forall>(i,U)\<in>L. spaced i U \<and> U\<subseteq>oct)"

definition six :: "(ax \<Rightarrow> cell \<Rightarrow> cell) \<Rightarrow> (ax \<Rightarrow> cell \<Rightarrow> cell) \<Rightarrow> (cell \<Rightarrow> cell) set" where
  "six A B = range A \<union> range B"

definition unpack_cell :: "cell \<Rightarrow> grid" where
  "unpack_cell p i = 2 * fst p i + (if snd p i then 1 else 0)"

definition neighbours :: "grid \<Rightarrow> grid set" where
  "neighbours x = {stride i r x |i r. r=1 \<or> r= -1}"

definition proper_six :: "(ax \<Rightarrow> cell \<Rightarrow> cell) \<Rightarrow> (ax \<Rightarrow> cell \<Rightarrow> cell) \<Rightarrow> bool" where
  "proper_six A B \<longleftrightarrow> (\<forall>g\<in>six A B. \<forall>x. g (g x)=x) \<and>
    (\<forall>x. (\<lambda>g. unpack_cell (g x)) ` six A B = neighbours (unpack_cell x))"

end
