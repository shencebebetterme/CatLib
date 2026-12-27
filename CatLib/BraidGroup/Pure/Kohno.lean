/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Magnus/InfinitesimalClass, Braid/Magnus/GradedLieEquiv, Braid/Magnus/LowerCentralGraded, Braid/KohnoLie/Proofs.
-/
module

public import CatLib.BraidGroup.Pure.LowerCentral
public import CatLib.LieTheory.DrinfeldKohno.Enveloping
public import CatLib.GroupTheory.LowerCentral.Generation
public import CatLib.GroupTheory.LowerCentral.Graded
public import CatLib.BraidGroup.Pure.Generators

@[expose] public section

/-
Classes of pure braids in the Drinfeld–Kohno Lie algebra.
-/

/-!
# Classes of pure braids in the Drinfeld–Kohno Lie algebra

On the term `k` of the lower central series of the pure braid group (numbered from `0`) the term
of degree `k + 1` of the Magnus expansion is the chord diagram of exactly one element of degree
`k + 1` of the Drinfeld–Kohno Lie algebra, the class of the braid. Classes are additive, vanish
on the next term and turn commutators into brackets, and they span each degree.

## Main definitions and results

* `CatLib.ArtinBraid.infinitesimalClass F k g`: the class, `0` outside the term `k`.
* `CatLib.ArtinBraid.infinitesimalClass_mul`, `infinitesimalClass_commutator`, `infinitesimalClass_pureA`.
* `CatLib.ArtinBraid.span_infinitesimalClass_eq`: the classes span.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped commutatorElement

namespace CatLib.ArtinBraid

open CatLib.ChordDiagram CatLib.LieTheory.DrinfeldKohno CatLib.GroupAlgebra MonoidAlgebra

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

omit [CharZero F] in
/-- The leading term of an element of a term of the lower central series is the diagram of an
element of the Drinfeld–Kohno Lie algebra. -/
theorem exists_toChords_eq_leading (k : ℕ) {g : ↥((endpointPerm n).ker)}
    (hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries k) :
    ∃ y : CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n),
      toChords F n y = leading F n (k + 1) (single g (1 : F) - 1) := by
  have h := Subgroup.mem_lieSpan_of_mem_lowerCentralSeries (R := F)
    (fun k g => leading F n (k + 1) (single g (1 : F) - 1)) (closure_pureA n)
    (fun k g hg h hh => leading_single_mul hg hh)
    (fun k g hg => leading_eq_zero (single_sub_one_mem_augPow_of_mem_lowerCentralSeries hg))
    (fun k g hg h => (leading_single_commutator (b := 0) hg (Subgroup.mem_top h)).trans
      (LieRing.of_associative_ring_bracket _ _).symm) k g hg
  have hle : LieSubalgebra.lieSpan F (HorizontalAlgebra F n)
      ((fun g => leading F n (0 + 1) (single g (1 : F) - 1)) ''
        {x | ∃ s t : Fin n, s < t ∧ x = pureA s t}) ≤ (toChords F n).range :=
    LieSubalgebra.lieSpan_le.mpr (by
      rintro _ ⟨_, ⟨s, t, hst, rfl⟩, rfl⟩
      exact ⟨gen F s t hst.ne,
        (toChords_gen F s t hst.ne).trans (leading_single_pureA_sub_one F hst.ne).symm⟩)
  exact hle h

open Classical in
/-- The class in degree `k + 1` of the Drinfeld–Kohno Lie algebra of an element of the term `k`
of the lower central series of the pure braid group, `0` outside that term. -/
noncomputable def infinitesimalClass (k : ℕ) (g : ↥((endpointPerm n).ker)) :
    CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n) :=
  if hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries k then
    (exists_toChords_eq_leading F k hg).choose else 0

variable {F} {a b : ℕ} {g h : ↥((endpointPerm n).ker)}

omit [CharZero F] in
/-- The diagram of the class is the leading term. -/
theorem toChords_infinitesimalClass
    (hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a) :
    toChords F n (infinitesimalClass F a g) = leading F n (a + 1) (single g (1 : F) - 1) := by
  rw [infinitesimalClass, dite_eq_left hg]
  exact (exists_toChords_eq_leading F a hg).choose_spec

/-- The class has degree `a + 1`. -/
theorem infinitesimalClass_mem (a : ℕ) (g : ↥((endpointPerm n).ker)) :
    infinitesimalClass F a g ∈ gradedPart F n (a + 1) := by
  by_cases hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a
  · refine mem_gradedPart_of_toChords_mem F ?_
    rw [toChords_infinitesimalClass hg]
    exact leading_mem n _ _
  · rw [infinitesimalClass, dite_eq_right hg]
    exact zero_mem _

/-- Classes are additive on a term of the lower central series. -/
theorem infinitesimalClass_mul
    (hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a)
    (hh : h ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a) :
    infinitesimalClass F a (g * h) = infinitesimalClass F a g + infinitesimalClass F a h := by
  refine toChords_injective F ?_
  rw [map_add, toChords_infinitesimalClass hg, toChords_infinitesimalClass hh,
    toChords_infinitesimalClass (mul_mem hg hh), leading_single_mul hg hh]

/-- Classes vanish on the next term. -/
theorem infinitesimalClass_eq_zero
    (hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries (a + 1)) :
    infinitesimalClass F a g = 0 := by
  refine toChords_injective F ?_
  rw [map_zero, toChords_infinitesimalClass
    (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ a) hg),
    leading_eq_zero (single_sub_one_mem_augPow_of_mem_lowerCentralSeries hg)]

/-- The class of a commutator is the bracket of the classes. -/
theorem infinitesimalClass_commutator
    (hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a)
    (hh : h ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries b)
    (hgh : ⁅g, h⁆ ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries (a + b + 1)) :
    infinitesimalClass F (a + b + 1) ⁅g, h⁆ =
      ⁅infinitesimalClass F a g, infinitesimalClass F b h⁆ := by
  refine toChords_injective F ?_
  rw [LieHom.map_lie, toChords_infinitesimalClass hg, toChords_infinitesimalClass hh,
    toChords_infinitesimalClass hgh, show a + b + 1 + 1 = a + 1 + (b + 1) by omega,
    leading_single_commutator hg hh, LieRing.of_associative_ring_bracket]

/-- The class of the braid `A s t` is the generator `t_st`. -/
theorem infinitesimalClass_pureA {s t : Fin n} (hst : s ≠ t) :
    infinitesimalClass F 0 (pureA s t) = gen F s t hst := by
  refine toChords_injective F ?_
  rw [toChords_infinitesimalClass (Subgroup.mem_top _), toChords_gen,
    leading_single_pureA_sub_one F hst]

/-- The bracket of a combination of classes with the class of a braid is a combination of classes
in the next degree. -/
theorem lie_mem_span_infinitesimalClass {y : CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n)}
    (hy : y ∈ Submodule.span F (infinitesimalClass F a ''
      ((⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a : Set ↥((endpointPerm n).ker))))
    (p : ↥((endpointPerm n).ker)) :
    ⁅y, infinitesimalClass F 0 p⁆ ∈ Submodule.span F (infinitesimalClass F (a + 1) ''
      ((⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries (a + 1) :
        Set ↥((endpointPerm n).ker))) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have hc : ⁅g, p⁆ ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries (a + 1) :=
      Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _)
    exact Submodule.subset_span
      ⟨_, hc, infinitesimalClass_commutator (b := 0) hg (Subgroup.mem_top _) hc⟩
  | zero => rw [zero_lie]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ c hx

variable (F n) in
/-- Classes span each degree of the Drinfeld–Kohno Lie algebra. -/
theorem span_infinitesimalClass_eq (a : ℕ) :
    Submodule.span F (infinitesimalClass F a ''
      ((⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a : Set ↥((endpointPerm n).ker))) =
      gradedPart F n (a + 1) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨g, -, rfl⟩
    exact infinitesimalClass_mem a g
  rw [gradedPart, FreeLieAlgebra.gradedPart_succ_eq_leftNormed]
  induction a with
  | zero =>
    rw [FreeLieAlgebra.leftNormed, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨i, j, hij, rfl⟩ := CatLib.ChordDiagram.Chord.exists_eq_mk c
    exact Submodule.subset_span
      ⟨pureA i j, Subgroup.mem_top _, infinitesimalClass_pureA hij⟩
  | succ a ih =>
    rw [FreeLieAlgebra.leftNormed, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨z, c⟩, hz, rfl⟩, rfl⟩
    obtain ⟨i, j, hij, rfl⟩ := CatLib.ChordDiagram.Chord.exists_eq_mk c
    have h := lie_mem_span_infinitesimalClass (ih (Submodule.mem_map_of_mem hz)) (pureA i j)
    rw [infinitesimalClass_pureA hij] at h
    rw [SetLike.mem_coe]
    exact (LieHom.map_lie (CatLib.LieTheory.DrinfeldKohno.mk F) z _).symm ▸ h

end CatLib.ArtinBraid

/-
The associated graded Lie algebra of the pure braid group and the Drinfeld–Kohno Lie algebra.
-/

/-!
# Lie algebras of classes of pure braids

Let a Lie algebra carry classes of the elements of the terms of the lower central series of the
pure braid group, as the associated graded Lie algebra does: additive, zero on the next term,
taking commutators to brackets and spanning; and let a linear map send each class to the class in
the Drinfeld–Kohno Lie algebra. Then the Drinfeld–Kohno Lie algebra is isomorphic to this Lie
algebra, each generator going to the class of the braid `A i j` and each degree onto the classes
of that degree (`CatLib.ArtinBraid.exists_lieEquiv_of_classes`).
-/

open scoped commutatorElement

namespace CatLib.ArtinBraid

open CatLib.ChordDiagram CatLib.LieTheory.DrinfeldKohno

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra F L]
  (c : ℕ → ↥((endpointPerm n).ker) → L) (Φ : L →ₗ[F] CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n))

/-- The terms of the lower central series of the pure braid group. -/
abbrev pureLCS (n : ℕ) : ℕ → Subgroup ↥((endpointPerm n).ker) :=
  (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries

/-- A Lie algebra of classes of pure braids with a linear map onto the classes in the
Drinfeld–Kohno Lie algebra is isomorphic to that Lie algebra. -/
theorem exists_lieEquiv_of_classes
    (hmul : ∀ a, ∀ g ∈ pureLCS n a, ∀ h ∈ pureLCS n a, c a (g * h) = c a g + c a h)
    (hnext : ∀ a, ∀ g ∈ pureLCS n (a + 1), c a g = 0)
    (hbracket : ∀ a b, ∀ g ∈ pureLCS n a, ∀ h ∈ pureLCS n b,
      c (a + b + 1) ⁅g, h⁆ = ⁅c a g, c b h⁆)
    (hspan : Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥((endpointPerm n).ker))) = ⊤)
    (hΦ : ∀ a, ∀ g ∈ pureLCS n a, Φ (c a g) = infinitesimalClass F a g) :
    ∃ e : CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n) ≃ₗ⁅F⁆ L,
      (∀ (i j : Fin n) (h : i ≠ j), e (gen F i j h) = c 0 (pureA i j)) ∧
      ∀ a, Submodule.map (e : CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n) →ₗ⁅F⁆ L).toLinearMap
          (gradedPart F n (a + 1)) =
        Submodule.span F (c a '' (pureLCS n a : Set ↥((endpointPerm n).ker))) := by
  have htop : ∀ g : ↥((endpointPerm n).ker), g ∈ pureLCS n 0 := fun g => Subgroup.mem_top g
  have hb1 : ∀ g h, c 1 ⁅g, h⁆ = ⁅c 0 g, c 0 h⁆ := fun g h =>
    hbracket 0 0 g (htop g) h (htop h)
  obtain ⟨φ, hφ⟩ := ExistsUnique.exists <| existsUnique_lieHom F (fun i j => c 0 (pureA i j))
    (fun i j _ => congrArg (c 0) (Subtype.ext (Pure.A_symm i j)))
    (fun i j l m hij hlm hil him hjl hjm => by
      rw [← hb1]
      exact hnext 1 _
        (commutator_A_mem_lowerCentralSeries_of_disjoint hij hlm hil him hjl hjm))
    (fun i j l hij hil hjl => by
      rw [← hmul 0 _ (htop _) _ (htop _), ← hb1]
      exact hnext 1 _ (commutator_A_mul_mem_lowerCentralSeries hij hil hjl))
  have hΦlie : ∀ x y, Φ ⁅x, y⁆ = ⁅Φ x, Φ y⁆ := by
    have key : ∀ a, ∀ g ∈ pureLCS n a, ∀ y, Φ ⁅c a g, y⁆ = ⁅Φ (c a g), Φ y⁆ := by
      intro a g hg y
      have hy : y ∈ Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥((endpointPerm n).ker))) := by
        rw [hspan]; exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, h, hh, rfl⟩ := Set.mem_iUnion.mp hy
        have hgh : ⁅g, h⁆ ∈ pureLCS n (a + b + 1) :=
          Group.LowerCentralGraded.commutator_le a b
            (Subgroup.commutator_mem_commutator hg hh)
        rw [← hbracket a b g hg h hh, hΦ _ _ hgh, hΦ _ _ hg, hΦ _ _ hh,
          infinitesimalClass_commutator hg hh hgh]
      | zero => rw [lie_zero, map_zero, lie_zero]
      | add u v _ _ hu hv => rw [lie_add, map_add, hu, hv, map_add, lie_add]
      | smul r u _ hu => rw [lie_smul, map_smul, hu, map_smul, lie_smul]
    intro x y
    have hx : x ∈ Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥((endpointPerm n).ker))) := by
      rw [hspan]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, g, hg, rfl⟩ := Set.mem_iUnion.mp hx
      exact key a g hg y
    | zero => rw [zero_lie, map_zero, zero_lie]
    | add u v _ _ hu hv => rw [add_lie, map_add, hu, hv, map_add, add_lie]
    | smul r u _ hu => rw [smul_lie, map_smul, hu, map_smul, smul_lie]
  let ψ : L →ₗ⁅F⁆ CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n) := { Φ with map_lie' := fun {x y} => hΦlie x y }
  have hψφ : ψ.comp φ = LieHom.id := lieHom_ext F fun i j h => by
    rw [LieHom.comp_apply, hφ, LieHom.id_apply]
    exact (hΦ 0 _ (htop _)).trans (infinitesimalClass_pureA h)
  have hleft : ∀ x, Φ (φ x) = x := fun x => LieHom.congr_fun hψφ x
  have hmem : ∀ a, ∀ g ∈ pureLCS n a, c a g ∈ φ.range := fun a g hg => by
    have hle : LieSubalgebra.lieSpan F L (c 0 '' {x | ∃ s t : Fin n, s < t ∧ x = pureA s t}) ≤
        φ.range := LieSubalgebra.lieSpan_le.mpr (by
      rintro _ ⟨_, ⟨s, t, hst, rfl⟩, rfl⟩
      exact ⟨gen F s t hst.ne, hφ s t hst.ne⟩)
    exact hle (Subgroup.mem_lieSpan_of_mem_lowerCentralSeries (R := F) c (closure_pureA n) hmul
      hnext (fun a g hg h => hbracket a 0 g hg h (htop h)) a g hg)
  have hright : ∀ a, ∀ g ∈ pureLCS n a, φ (infinitesimalClass F a g) = c a g := fun a g hg => by
    obtain ⟨x, hx⟩ := hmem a g hg
    have h := hΦ a g hg
    rw [← hx] at h ⊢
    exact congrArg φ (h.symm.trans (hleft x))
  have hsurj : Function.Surjective φ := by
    intro y
    have hy : y ∈ Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥((endpointPerm n).ker))) := by
      rw [hspan]; exact Submodule.mem_top
    have hle : Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥((endpointPerm n).ker))) ≤
        φ.range.toSubmodule :=
      Submodule.span_le.mpr (Set.iUnion_subset fun a => Set.image_subset_iff.mpr (hmem a))
    exact hle hy
  refine ⟨LieEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩,
    fun i j h => hφ i j h, fun a => ?_⟩
  rw [← span_infinitesimalClass_eq F n a, Submodule.map_span, Set.image_image]
  exact congrArg (Submodule.span F) (Set.image_congr fun g hg => hright a g hg)

end CatLib.ArtinBraid

/-
The graded Lie algebra of the lower central series of the pure braid group.
-/

/-!
# The graded Lie algebra of the lower central series of the pure braid group

The classes in the Drinfeld–Kohno Lie algebra define a linear map on the graded Lie algebra of
the lower central series of the pure braid group, and so that Lie algebra is isomorphic to the
Drinfeld–Kohno Lie algebra (`CatLib.ArtinBraid.exists_lieEquiv_lowerCentralGradedAux`).
-/

open scoped TensorProduct DirectSum commutatorElement

namespace CatLib.ArtinBraid

open CatLib.ChordDiagram Group Group.LowerCentralGraded

attribute [local instance] Group.LowerCentralGraded.commGroupQuot

variable (F : Type*) [Field F] [CharZero F] {n : ℕ}

/-- The classes in the Drinfeld–Kohno Lie algebra on a quotient of two consecutive terms. -/
noncomputable def quotClass (k : ℕ+) :
    Piece ↥((endpointPerm n).ker) k →ₗ[ℤ] CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n) :=
  (MonoidHom.toAdditiveLeft (QuotientGroup.lift (nextTerm ↥((endpointPerm n).ker) k)
    (MonoidHom.mk' (fun g : term ↥((endpointPerm n).ker) k =>
        Multiplicative.ofAdd (infinitesimalClass F k.natPred (g : ↥((endpointPerm n).ker))))
      fun g h => congrArg Multiplicative.ofAdd (infinitesimalClass_mul g.2 h.2))
    fun g hg => congrArg Multiplicative.ofAdd (infinitesimalClass_eq_zero
      (by rw [PNat.natPred_add_one]; exact hg)))).toIntLinearMap

/-- The classes in the Drinfeld–Kohno Lie algebra on the graded Lie algebra of the lower central
series. -/
noncomputable def gradedClass :
    LowerCentralGraded F ↥((endpointPerm n).ker) →ₗ[F] CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n) :=
  DirectSum.toModule F ℕ+ _ fun k => LinearMap.liftBaseChange F (quotClass F k)

/-- The linear map on a class. -/
theorem gradedClass_cls (k : ℕ+) (g : term ↥((endpointPerm n).ker) k) :
    gradedClass F (cls F k g) = infinitesimalClass F k.natPred (g : ↥((endpointPerm n).ker)) := by
  rw [cls, incl, gradedClass]
  erw [DirectSum.toModule_lof]
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

open Classical in
/-- The class of a braid in degree `a + 1` of the graded Lie algebra, `0` outside its term. -/
noncomputable def gradedOf (a : ℕ) (g : ↥((endpointPerm n).ker)) :
    LowerCentralGraded F ↥((endpointPerm n).ker) :=
  if hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a then
    cls F a.succPNat ⟨g, hg⟩ else 0

variable {F}

omit [CharZero F] in
/-- The class of a braid that lies in the term. -/
theorem gradedOf_of_mem {a : ℕ} {g : ↥((endpointPerm n).ker)}
    (hg : g ∈ (⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a) :
    gradedOf F a g = cls F a.succPNat ⟨g, hg⟩ :=
  dite_eq_left hg

variable (F n) in
omit [CharZero F] in
/-- The part of degree `a + 1` is spanned by the classes. -/
theorem degreePart_eq_span (a : ℕ) :
    degreePart F ↥((endpointPerm n).ker) a.succPNat = Submodule.span F (gradedOf F a ''
      ((⊤ : Subgroup ↥((endpointPerm n).ker)).lowerCentralSeries a : Set ↥((endpointPerm n).ker))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul r q =>
      induction q using Additive.rec with | _ q => ?_
      induction q using QuotientGroup.induction_on with | H g => ?_
      have e : r ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk g : Quot ↥((endpointPerm n).ker) a.succPNat) =
          r • ((1 : F) ⊗ₜ[ℤ]
            Additive.ofMul (QuotientGroup.mk g : Quot ↥((endpointPerm n).ker) a.succPNat)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [e, map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨g, g.2, gradedOf_of_mem g.2⟩)
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  · rintro _ ⟨g, hg, rfl⟩
    rw [gradedOf_of_mem hg]
    exact ⟨_, rfl⟩

variable (F n) in
/-- The Drinfeld–Kohno Lie algebra is the graded Lie algebra of the lower central series of the
pure braid group, degree by degree, a generator going to the class of its braid. -/
theorem exists_lieEquiv_lowerCentralGradedAux :
    ∃ e : CatLib.LieTheory.DrinfeldKohno.Algebra F (Fin n) ≃ₗ⁅F⁆ LowerCentralGraded F ↥((endpointPerm n).ker),
      (∀ k : ℕ+, (CatLib.LieTheory.DrinfeldKohno.gradedPart F n k).map e.toLieHom.toLinearMap =
        degreePart F ↥((endpointPerm n).ker) k) ∧
      ∀ (i j : Fin n) (h : i ≠ j), e (CatLib.LieTheory.DrinfeldKohno.gen F i j h) =
        classOf F 1 (pureA i j) (Subgroup.mem_top _) := by
  obtain ⟨e, he, hdeg⟩ := exists_lieEquiv_of_classes (gradedOf F) (gradedClass F (n := n))
    (fun a g hg h hh => by
      rw [gradedOf_of_mem hg, gradedOf_of_mem hh, gradedOf_of_mem (mul_mem hg hh), ← cls_mul]
      rfl)
    (fun a g hg => by
      rw [gradedOf_of_mem (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ a) hg)]
      exact cls_eq_zero F hg)
    (fun a b g hg h hh => by
      have hgh : ⁅g, h⁆ ∈ pureLCS n (a + b + 1) :=
        commutator_mem hg hh le_rfl
      rw [gradedOf_of_mem hg, gradedOf_of_mem hh, gradedOf_of_mem hgh]
      refine (cls_congr F (k := (a + b + 1).succPNat) (k' := a.succPNat + b.succPNat)
        (g := ⟨⁅g, h⁆, hgh⟩) (g' := ⟨⁅g, h⁆, commutator_mem hg hh (natPred_add _ _).le⟩)
        ?_ rfl).trans
        (bracketHom_cls F a.succPNat b.succPNat ⟨g, hg⟩ ⟨h, hh⟩).symm
      exact PNat.eq (by simp only [PNat.add_coe, Nat.succPNat_coe]; omega))
    (eq_top_iff.mpr fun z _ => by
      induction z using induction_incl with
      | zero => exact zero_mem _
      | incl k w =>
        obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a.succPNat := ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩
        have hw : incl F _ a.succPNat w ∈ degreePart F ↥((endpointPerm n).ker) a.succPNat := ⟨w, rfl⟩
        rw [degreePart_eq_span] at hw
        exact Submodule.span_mono
          (Set.subset_iUnion
            (fun a => gradedOf F a '' (pureLCS n a : Set ↥((endpointPerm n).ker))) a) hw
      | add u v hu hv => exact add_mem (hu trivial) (hv trivial))
    (fun a g hg => by rw [gradedOf_of_mem hg, gradedClass_cls]; rfl)
  refine ⟨e, fun k => ?_, fun i j h => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a.succPNat := ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩
    rw [degreePart_eq_span, Nat.succPNat_coe]
    exact hdeg a
  · rw [he i j h, gradedOf_of_mem (Subgroup.mem_top _)]
    rfl

end CatLib.ArtinBraid

/-!
# Kohno's theorem on the lower central series of the pure braid group: proof

The classes of the braids `A i j` satisfy the infinitesimal pure braid relations, and the leading
terms of the Magnus expansion give the inverse map.
-/

namespace CatLib.ArtinBraid
namespace Pure

open CatLib.ChordDiagram Group

/-- **Kohno's theorem on the rational associated graded Lie algebra of the pure braid group.** The
braids `A_ij` generate the pure braid group, and its rational graded Lie algebra of the lower
central series is the Drinfeld–Kohno Lie algebra, `t_ij` going to the class of `A_ij`.

Route: pure braids are combed (`CatLib.ArtinBraid.combing`), so the `A_ij` generate
(`CatLib.ArtinBraid.Pure.closure_A_of_lt`). The product is almost direct
(`CatLib.ArtinBraid.single_pureArtin_sub_single_mem_augPow_two`), so the powers of the augmentation ideal are
products (`CatLib.GroupAlgebra.augPow_le_fil`). Hence the Magnus expansion of combed braids respects
degrees (`CatLib.ArtinBraid.magnusLin_mem_degreeGE`), and its leading terms invert the map from horizontal chord
diagrams to the graded group ring (`CatLib.ArtinBraid.grLeading_canonical`), the associative form of the book.
Departure: the book only alludes to the Lie form. Here the Drinfeld–Kohno Lie algebra embeds into
the diagrams (`CatLib.LieTheory.DrinfeldKohno.toChords_injective`), where the leading terms of
the lower central series invert `t_ij ↦ A_ij` (`CatLib.ArtinBraid.exists_lieEquiv_of_classes`). -/
theorem exists_lieEquiv_lowerCentralGraded (n : ℕ) :
    Subgroup.closure {g : GroupOn n | ∃ i j : Fin n, i < j ∧ g = A i j} = (endpointPerm n).ker ∧
    ∃ e : CatLib.LieTheory.DrinfeldKohno.Algebra ℚ (Fin n) ≃ₗ⁅ℚ⁆ LowerCentralGraded ℚ ((endpointPerm n).ker),
      (∀ k : ℕ+, (CatLib.LieTheory.DrinfeldKohno.gradedPart ℚ n k).map e.toLieHom.toLinearMap =
        LowerCentralGraded.degreePart ℚ ((endpointPerm n).ker) k) ∧
      ∀ (i j : Fin n) (hij : i < j), ∃ hA : A i j ∈ (endpointPerm n).ker,
        e (CatLib.LieTheory.DrinfeldKohno.gen ℚ i j hij.ne) =
          LowerCentralGraded.classOf ℚ 1 (⟨A i j, hA⟩ : (endpointPerm n).ker)
            (Subgroup.mem_top (⟨A i j, hA⟩ : (endpointPerm n).ker)) := by
  obtain ⟨e, hdeg, hgen⟩ := exists_lieEquiv_lowerCentralGradedAux ℚ n
  exact ⟨closure_A_of_lt n, e, hdeg, fun i j hij => ⟨A_mem i j, hgen i j hij.ne⟩⟩

end Pure
end CatLib.ArtinBraid
