/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Topology.Pachner.SphereLinks

/-! # Pachner moves between piecewise linearly equivalent triangulations

Use the existing exchange calculus for spherical links. We carry the
permutation of vertices through the chain, obtaining actual moves of the
prescribed dimension on the original vertex type.
-/

@[expose] public section
namespace Pachner
open Finset PreAbstractSimplicialComplex Geometry.SimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {n : ℕ}
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

/-- Move all the relabellings to the end of a dimension-preserving exchange chain. -/
theorem Chain.exists_bistellar_moves {T : Set (Finset V)}
    (h : Chain (some (n + 1)) (augment K) T) :
    ∃ (K' : PreAbstractSimplicialComplex V) (π : Equiv.Perm V),
      Relation.ReflTransGen (IsBistellarMoveOfDim n) K K' ∧ T = rename π (augment K') := by
  induction h with
  | refl => exact ⟨K, Equiv.refl V, .refl, (rename_id _).symm⟩
  | tail _ hstep ih =>
    obtain ⟨P, π, hmoves, rfl⟩ := ih
    obtain ⟨hπP, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨τ, rfl⟩⟩ := hstep
    · have hinj : Set.InjOn (π.symm : V → V) Set.univ := π.symm.injective.injOn
      have hback : rename π.symm (rename π (augment P)) = augment P := by
        rw [rename_rename, Equiv.symm_comp_self, rename_id]
      have hU : ∀ t ∈ rename π (augment P), (t : Set V) ⊆ Set.univ := fun _ _ => Set.subset_univ _
      have adm : IsAdmissible (some (n + 1)) (augment P) (A.image π.symm) (Q.image π.symm) := by
        intro d hd
        constructor
        · rw [card_image_of_injective _ π.symm.injective, card_image_of_injective _ π.symm.injective]
          exact (hadm d hd).1
        · intro w hAw hQw hm
          have hw : (A.image π.symm ∪ w).image π = A ∪ w.image π := by
            rw [image_union, image_image, Equiv.self_comp_symm, image_id]
          apply image_eq_empty.1 ((hadm d hd).2 (w.image π) ?_ ?_ ⟨_, hm, hw⟩)
          all_goals
            rw [disjoint_left]
            intro x hx hxw
            obtain ⟨y, hy, rfl⟩ := mem_image.1 hxw
          · exact disjoint_left.1 hAw (mem_image.2 ⟨_, hx, π.symm_apply_apply y⟩) hy
          · exact disjoint_left.1 hQw (mem_image.2 ⟨_, hx, π.symm_apply_apply y⟩) hy
      obtain ⟨P', step, eq⟩ := exists_isBistellarMoveOfDim (hback ▸ hπP.rename π.symm)
        (hback ▸ hAQ.rename hinj hU (Set.subset_univ _)) adm
      refine ⟨P', π, hmoves.tail step, ?_⟩
      rw [eq, rename_exchange (U := Set.univ) π.injective.injOn (fun _ _ => Set.subset_univ _)
        (Set.subset_univ _) (Set.subset_univ _), image_image, image_image,
        Equiv.self_comp_symm, image_id, image_id]
    · exact ⟨P, π.trans τ, hmoves, by rw [rename_rename, Equiv.coe_trans]⟩

/-- Pachner's theorem (R976). If a finite triangulation of a closed combinatorial
manifold is PL equivalent to another finite complex, the former is related to
the latter by genuine bistellar moves followed by one simplicial isomorphism. -/
theorem exists_bistellar_chain_of_plEquiv [Infinite V]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {M : Geometry.SimplicialComplex ℝ E} (hM : M.IsCombinatorialManifold n)
    (hK : K.faces.Finite) (hL : L.faces.Finite) (φ : PLEquiv K.realization M)
    (e : PLEquiv K.realization L.realization) :
    ∃ K' : PreAbstractSimplicialComplex V,
      Relation.ReflTransGen (IsBistellarMoveOfDim n) K K' ∧ IsIsomorphic K' L := by
  obtain ⟨f, hf, hch⟩ := exists_chain_of_plEquiv hK hL e
  obtain ⟨K', π, hmoves, hX⟩ := (hch.chain_of_hasSphereLinks n.succ_pos
    (hasSphereLinks_of_plEquiv hK hM φ)).exists_bistellar_moves
  refine ⟨K', hmoves, ?_⟩
  have heq : L.map (π.symm ∘ f) = K' := augment_injective <| by
    rw [augment_map, ← rename_rename, hX, rename_rename, Equiv.symm_comp_self, rename_id]
  have key := isIsomorphic_map L (f := π.symm ∘ f) (g := id)
    (π.symm.injective.comp_injOn hf) (Set.injOn_id _)
  have hid : L.map id = L :=
    PreAbstractSimplicialComplex.ext (by simp [PreAbstractSimplicialComplex.map])
  rwa [heq, hid] at key

end Pachner
