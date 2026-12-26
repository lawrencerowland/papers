  val checker = Proof_Checker.thm_of_proof here
  fun verify thm =
    let
      val prf = Proof_Syntax.standard_proof_of {full=true, expand_name=Thm.expand_name thm} thm
      val closed = Proofterm.forall_intr_variables (Thm.prop_of thm) prf
      (* Freeze the proof and its proposition together. This applies the
         very same renaming to all polymorphic type variables on both sides. *)
      val expected = Proofterm.forall_intr_variables_term (Thm.prop_of thm)
      val (Proofterm.% (frozen, SOME target), _) =
        Proofterm.freeze_thaw_prf (Proofterm.% (closed, SOME expected))
      val reconstructed = checker frozen
      val equal = Envir.beta_eta_contract target aconv
                  Envir.beta_eta_contract (Thm.prop_of reconstructed)
    in
      if equal andalso null (Thm.hyps_of reconstructed) then ()
      else error ("Mismatch in replay of " ^ Thm.string_of_thm_global here thm ^
        " vs " ^ Thm.string_of_thm_global here reconstructed)
    end
    handle ERROR msg => error ("Reconstruction failed at " ^ Thm.string_of_thm_global here thm ^ " >> " ^ msg)
      | THM (msg, _, _) => error ("THM at " ^ Thm.string_of_thm_global here thm ^ " >> " ^ msg)
  val _ = List.app verify thms
  val _ = writeln ("Reconstructed the proof terms of " ^ string_of_int (length thms) ^ " static facts.")
