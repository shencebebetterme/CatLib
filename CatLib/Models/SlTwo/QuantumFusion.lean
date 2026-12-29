/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:06:54 +08:00
-/
module

public import CatLib.Models.SlTwo.QuantumTilting
public import CatLib.Models.SlTwo.Pieri
public import CatLib.HopfAlgebra.Quantum.SL2.SchurBlocks
public import CatLib.HopfAlgebra.Quantum.SL2.DirectSums
public import CatLib.HopfAlgebra.Quantum.SL2.TiltingQuotient

/-! # The divided-power tilting quotient at level ℓ

The Weyl module of highest weight ℓ+1 vanishes, whereas those of
weights 0 through ℓ form the complete list of simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open CategoryTheory MonoidalCategory CategoryTheory.Semisimple Generators Limits SlTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k : Type} [Field k] {q : kˣ} {ℓ : ℕ} (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2))
local notation "P" => Tilting.project q
local notation "C" => Tilting.Quotient q

include h in
theorem tensorStable : TensorStable (Tilting.qtrace q).relation :=
  Tilting.tensorStable (not_self_inverse h) (schur h) (resolve h)

abbrev image (n : ℕ) (hn : n ≤ ℓ+1) := (P).obj (tilting h n hn)

/-- A complete system of orthogonal Schur generators. -/
def generators : SchurGenerators k (SlTwo.Weight ℓ) (C) :=
  Summand.schurGenerators (L := alcove q ℓ) (G := fundamental q)
    (fun a => presentation h a.val (le_of_lt a.isLt)) (schur h) (resolve h)

abbrev simpleObject (a : SlTwo.Weight ℓ) : C := (generators h).obj a

instance simple (a : SlTwo.Weight ℓ) : Simple (simpleObject h a) :=
  (generators h).simple_obj a

theorem exhaustive (S : C) [Simple S] : ∃! a, Nonempty (simpleObject h a ≅ S) :=
  (generators h).existsUnique_iso_simple S

theorem wall_isZero : IsZero (image h (ℓ+1) le_rfl) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [image,← (P).map_id]
  exact Summand.project_zero _ (wall h)

theorem finrank_image (c : SlTwo.Weight ℓ) (n : ℕ) (hn : n ≤ ℓ+1) :
    Module.finrank k (simpleObject h c ⟶ image h n hn) = if c.val = n then 1 else 0 := by
  rcases eq_or_lt_of_le hn with rfl | lt
  · rw [ite_eq_right (by omega)]
    have : Subsingleton (simpleObject h c ⟶ image h (ℓ+1) le_rfl) :=
      ⟨fun f g => (wall_isZero h).eq_of_tgt f g⟩
    exact Module.finrank_zero_of_subsingleton
  · let d := generators h
    exact (finrank_hom_family d.homOrthogonal d.scalar_end d.generator_id_ne_zero c ⟨n,lt⟩).trans
      (if_congr Fin.ext_iff rfl rfl)

theorem finrank_pair (c : SlTwo.Weight ℓ) (n : ℕ) (hn : n+1 ≤ ℓ) :
    Module.finrank k (simpleObject h c ⟶
      (P).obj (tilting h (n+1) (by omega) ⊗ Tilting.standard q)) =
      if c.val = n+2 ∨ c.val = n then 1 else 0 := by
  let U := tilting h (n+2) (by omega)
  let D := tilting h n (by omega)
  let T := tilting h (n+1) (by omega) ⊗ Tilting.standard q
  have l := qint_ne_zero h (m := n+2) (by omega)
  have b := not_self_inverse h
  let i : U ⟶ T := ⟨up q n, up_divided q n b l⟩
  let p : T ⟶ U := ⟨upProj q n, upProj_divided q n b l⟩
  let j : D ⟶ T := ⟨down q n, down_divided q n b l⟩
  let r : T ⟶ D := ⟨downProj q n, downProj_divided q n b l⟩
  have z := denominator q n l
  obtain ⟨e₁,e₂,e₃,e₄⟩ := orthogonality q n z
  have : Module.Finite k (simpleObject h c ⟶ (P).obj U) := (generators h).hom_finite c _
  have : Module.Finite k (simpleObject h c ⟶ (P).obj D) := (generators h).hom_finite c _
  refine (finrank_hom_of_binary_map (K := k) (P) i p j r (Subtype.ext e₁) (Subtype.ext e₄)
    (Subtype.ext e₃) (Subtype.ext e₂) (Subtype.ext (total q n z)) (simpleObject h c)).trans ?_
  change Module.finrank k (simpleObject h c ⟶ image h (n+2) _) +
    Module.finrank k (simpleObject h c ⟶ image h n _) = _
  rw [finrank_image,finrank_image]
  split_ifs <;> omega


variable [TensorStable (Tilting.qtrace q).relation]

/-- The two endpoint cases are the unit constraint and the vanishing of
the wall object. -/
theorem pieri (pos : 0 < ℓ) :
    SlTwo.Pieri (generators h) ((P).obj (Tilting.standard q)) pos where
  zero := ⟨(P).mapIso (zeroIso h)⟩
  one := ⟨(P).mapIso (oneIso h)⟩
  step := by
    rintro c ⟨_ | n, hn⟩
    · let e := whiskerRightIso ((P).mapIso (zeroIso h)) ((P).obj (Tilting.standard q)) ≪≫
        (λ_ _) ≪≫ ((P).mapIso (oneIso h)).symm
      refine (Linear.homCongr k (Iso.refl (simpleObject h c)) e).finrank_eq.trans ?_
      exact (finrank_image h c 1 (by omega)).trans (if_congr (by simp) rfl rfl)
    · exact (finrank_pair h c n (by omega)).trans (if_congr (by simp) rfl rfl)

theorem multiplicity (pos : 0 < ℓ) (a b c : SlTwo.Weight ℓ) :
    Module.finrank k (simpleObject h c ⟶ simpleObject h a ⊗ simpleObject h b) =
      SlTwo.fusion ℓ a b c := (pieri h pos).multiplicity a b c

theorem decomposition (pos : 0 < ℓ) (a b : SlTwo.Weight ℓ) :
    ∃ B : Bicone (fun c : {c : SlTwo.Weight ℓ // SlTwo.fusion ℓ a b c = 1} => simpleObject h c.val),
      B.pt = simpleObject h a ⊗ simpleObject h b ∧ Nonempty B.IsBilimit :=
  (pieri h pos).decomposition a b

end CatLib.QuantumSL2.Weyl
