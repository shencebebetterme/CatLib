/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:08:05 +08:00
-/
import CatLib.HopfAlgebra.GroupLikeOrder
import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerRight

/-! EGNO 6.2.6–7 over any field, without a separate finiteness hypothesis on B. -/
open CatLib
variable (k : Type*) [Field k] {B H : Type*} [Ring B] [Ring H]

example [Bialgebra k H] :
    Function.Injective (MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H)) :=
  liftGroupLikeBialgHom_injective k H

variable [HopfAlgebra k H]

example (G : Subgroup (GroupLike k H)) : Function.Injective (groupLikeSubgroupMap k H G) :=
  groupLikeSubgroupMap_injective k H G

variable [FiniteDimensional k H]

example [HopfAlgebra k B] (f : B →ₐc[k] H) (hf : Function.Injective f) :
    Module.finrank k B ∣ Module.finrank k H :=
  finrank_dvd_of_injective_bialgHom_of_field k f hf

example : Nat.card (GroupLike k H) ∣ Module.finrank k H := card_groupLike_dvd_finrank k H

example (g : GroupLike k H) : orderOf g ∣ Module.finrank k H :=
  orderOf_groupLike_dvd_finrank k H g

example (g : H) (hg : IsGroupLikeElem k g) : orderOf g ∣ Module.finrank k H :=
  orderOf_dvd_finrank_of_isGroupLikeElem k H hg

#print axioms CatLib.bialgHom_baseChange_injective
#print axioms CatLib.finrank_dvd_of_baseChange
#print axioms CatLib.finrank_dvd_of_injective_bialgHom_of_field
#print axioms CatLib.liftGroupLikeBialgHom_basis
#print axioms CatLib.liftGroupLikeBialgHom_injective
#print axioms CatLib.finite_groupLike
#print axioms CatLib.groupLikeSubgroupMap_injective
#print axioms CatLib.groupLikeSubgroupMap_antipode
#print axioms CatLib.card_groupLike_dvd_finrank
#print axioms CatLib.card_groupLike_subgroup_dvd_finrank
#print axioms CatLib.orderOf_groupLike_dvd_finrank
#print axioms CatLib.orderOf_dvd_finrank_of_isGroupLikeElem

section
variable [HopfAlgebra k B] [HopfAlgebra k H] [FiniteDimensional k H]

example (f : B →ₐc[k] H) :
    Module.Free f.toAlgHom.range H ∧ Module.Free f.toAlgHom.range.op H :=
  ⟨(hopf_image_freeness k f).2.1, (hopf_image_freeness k f).2.2.1⟩

example (f : B →ₐc[k] H) (hf : Function.Injective f) :
    letI := Module.compHom H f.toAlgHom.toRingHom
    letI := Module.compHom H (RingHom.op f.toAlgHom.toRingHom)
    ∃ n : ℕ, 0 < n ∧ Module.finrank k H = Module.finrank k B * n ∧
      Nonempty (H ≃ₗ[B] (Fin n → B)) ∧ Nonempty (H ≃ₗ[Bᵐᵒᵖ] (Fin n → Bᵐᵒᵖ)) :=
  hopf_embedding_bases k f hf

#print axioms CatLib.hopf_image_freeness
#print axioms CatLib.hopf_embedding_bases
#print axioms CatLib.exists_right_basis_of_injective_bialgHom
#print axioms CatLib.free_right_of_injective_bialgHom
end
