section \<open>Countably many dense requests in ZF\<close>
theory Dense_Requests imports ZF
begin

text \<open>The relation points from a stronger condition to a weaker one.
  Countable refers to the number of dense sets and to each antichain.
  There is no size restriction on the whole partial order.\<close>

definition request_order :: "[i,i]\<Rightarrow>o" where
  "request_order(P,r) \<equiv> P\<noteq>0 \<and> r\<subseteq>P\<times>P \<and> (\<forall>x\<in>P. \<langle>x,x\<rangle>\<in>r) \<and>
   (\<forall>x\<in>P. \<forall>y\<in>P. \<langle>x,y\<rangle>\<in>r \<longrightarrow> \<langle>y,x\<rangle>\<in>r \<longrightarrow> x=y) \<and>
   (\<forall>x\<in>P. \<forall>y\<in>P. \<forall>z\<in>P. \<langle>x,y\<rangle>\<in>r \<longrightarrow> \<langle>y,z\<rangle>\<in>r \<longrightarrow> \<langle>x,z\<rangle>\<in>r)"

definition together :: "[i,i,i,i]\<Rightarrow>o" where
  "together(P,r,x,y) \<equiv> \<exists>z\<in>P. \<langle>z,x\<rangle>\<in>r \<and> \<langle>z,y\<rangle>\<in>r"

definition req_ccc :: "[i,i]\<Rightarrow>o" where
  "req_ccc(P,r) \<equiv> \<forall>A\<in>Pow(P). (\<forall>x\<in>A. \<forall>y\<in>A. together(P,r,x,y) \<longrightarrow> x=y) \<longrightarrow> A \<lesssim> nat"

definition req_dense :: "[i,i,i]\<Rightarrow>o" where
  "req_dense(P,r,D) \<equiv> D\<subseteq>P \<and> (\<forall>x\<in>P. \<exists>y\<in>D. \<langle>y,x\<rangle>\<in>r)"

definition req_open :: "[i,i,i]\<Rightarrow>o" where
  "req_open(P,r,D) \<equiv> \<forall>x\<in>D. \<forall>y\<in>P. \<langle>y,x\<rangle>\<in>r \<longrightarrow> y\<in>D"

definition number_dense :: "[i,i,i]\<Rightarrow>o" where
  "number_dense(P,r,D) \<equiv> D\<in>nat->Pow(P) \<and> (\<forall>n\<in>nat. req_dense(P,r,D`n))"

end
