/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:03:22 +08:00
-/
module

public import CatLib.Models.SlTwo.PieriTower
public import CatLib.FusionCategory.Frobenius.AdjunctionGraph
public import CatLib.FusionCategory.Frobenius.LocalTracePair
public import CatLib.FusionCategory.FusionChannels.PowerRecognition
public import CatLib.CategoryTheory.Monoidal.TensorLinkAdjunction
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing
public import CatLib.CategoryTheory.Semisimple.SchurEquivalence
public import CatLib.CategoryTheory.Semisimple.SchurTensor

/-! # Tensor comparison from the fundamental fusion graph

Two type A₁ Pieri systems have the same path graph. Its positive dimension
vector has eigenvalue below two. Equality of the self-pairing loops then
lifts the correspondence of simple labels to an equivalence intertwining
the right tensor adjunctions. The two parities of the tower together give
a coherent monoidal comparison on every object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- Closing a self-adjoint right tensor action produces the loop scalar
on every object. -/
theorem tensorRightAdjunction_loop {M : Type*} [Category* M] [MonoidalCategory M]
    [Preadditive M] [Linear ℂ M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]
    {X : M} [p : ExactPairing X X] {t : ℂ}
    (h : η_ X X ≫ ε_ X X = t • 𝟙 (𝟙_ M)) (Z : M) :
    (tensorRightAdjunction X X).unit.app Z ≫ (tensorRightAdjunction X X).counit.app Z =
      t • 𝟙 Z := by
  change p.coevaluation' ≫ p.evaluation' = _ at h
  rw [Frobenius.LocalTrace.loop p p, h]
  simp [BlockMorita.rightUnitAction]

namespace SlTwo.Pieri
variable {ℓ : ℕ} {pos : 0 < ℓ}
    {C D : Type*} [Category.{0} C] [FusionCategory ℂ C] [Category.{0} D] [FusionCategory ℂ D]
    {d : SchurGenerators ℂ (Weight ℓ) C} {e : SchurGenerators ℂ (Weight ℓ) D}
    {X : C} {Y : D} (r : Pieri d X pos) (s : Pieri e Y pos)
    [ExactPairing X X] [ExactPairing Y Y] {a : ℂ}
    (h : η_ X X ≫ ε_ X X = a • 𝟙 (𝟙_ C)) (g : η_ Y Y ≫ ε_ Y Y = a • 𝟙 (𝟙_ D))

include r s h g

/-- The label-preserving equivalence can be chosen to intertwine both evaluations. -/
theorem equivalence_of_loop :
    ∃ E : C ≌ D, E.functor.Linear ℂ ∧
      (∀ i, Nonempty (E.functor.obj (d.obj i) ≅ e.obj i)) ∧
      ∃ T : E.functor ⋙ tensorRight Y ≅ tensorRight X ⋙ E.functor, ∀ x,
        (tensorRight Y).map (T.hom.app x) ≫ T.hom.app ((tensorRight X).obj x) ≫
          E.functor.map ((tensorRightAdjunction X X).counit.app x) =
            (tensorRightAdjunction Y Y).counit.app (E.functor.obj x) := by
  let L := d.simpleClassEquiv
  let R := e.simpleClassEquiv
  let u := L.symm.trans R
  have ul (i : Weight ℓ) : u (L i) = R i := congrArg R (L.symm_apply_apply i)
  let := Fintype.ofEquiv _ L
  let m (i j : SimpleClass C) := Module.finrank ℂ (j.rep ⟶ i.rep ⊗ X)
  have src (i j : Weight ℓ) : m (L i) (L j) =
      if j.val = i.val + 1 ∨ j.val + 1 = i.val then 1 else 0 :=
    (Linear.homCongr ℂ (d.simpleClassRepIso j)
      (d.simpleClassRepIso i ⊗ᵢ Iso.refl X)).finrank_eq.trans (r.step j i)
  have sym (i j : SimpleClass C) : m i j = m j i := by
    obtain ⟨i,rfl⟩ := L.surjective i
    obtain ⟨j,rfl⟩ := L.surjective j
    rw [src,src]
    split_ifs <;> omega
  have tar (i j : SimpleClass C) :
      Module.finrank ℂ ((u j).rep ⟶ (u i).rep ⊗ Y) = m i j := by
    obtain ⟨i,rfl⟩ := L.surjective i
    obtain ⟨j,rfl⟩ := L.surjective j
    rw [src,ul,ul]
    exact (Linear.homCongr ℂ (e.simpleClassRepIso j)
      (e.simpleClassRepIso i ⊗ᵢ Iso.refl Y)).finrank_eq.trans (s.step j i)
  have fp (i : SimpleClass C) :
      ∑ j, (m i j : ℝ) * fusionFPDim ℂ j.rep = fusionFPDim ℂ X * fusionFPDim ℂ i.rep := by
    rw [mul_comm, ← fusionFPDim_tensor]
    exact (fusionFPDim_sum_simples ℂ (i.rep ⊗ X)).symm
  have small := fpDim_lt_two_of_coxeter (by omega) r.dim
  obtain ⟨E, lin, iso, T⟩ := Semisimple.equivalence_of_adjunction_graph
    (IsMultifusionCategory.semisimple ℂ) (IsMultifusionCategory.semisimple ℂ)
    (tensorRightAdjunction X X) (tensorRightAdjunction Y Y) _
    (tensorRightAdjunction_loop h) (tensorRightAdjunction_loop g)
    m sym (fun i => fusionFPDim ℂ i.rep) (fusionFPDim_rep_pos ℂ) fp u
    (fun _ _ => rfl) tar small
  refine ⟨E, lin, fun i => ?_, T⟩
  have b := (iso (L i)).some
  rw [ul] at b
  exact ⟨E.functor.mapIso (d.simpleClassRepIso i).symm ≪≫ b ≪≫ e.simpleClassRepIso i⟩

/-- A linear functor matching the two labelled Schur families admits a
strong monoidal structure whenever the fundamental loops agree. -/
theorem monoidal_of_loop (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
    (lines : ∀ i, Nonempty (F.obj (d.obj i) ≅ e.obj i)) : Nonempty F.Monoidal := by
  obtain ⟨E,lin,w,T⟩ := r.equivalence_of_loop s h g
  let := Functor.additive_of_preserves_binary_products E.functor
  obtain ⟨P,p⟩ := TensorLink.exists_dual_of_counit T
  let unit : 𝟙_ D ≅ E.functor.obj (𝟙_ C) :=
    s.zero.some.symm ≪≫ (w 0).some.symm ≪≫ E.functor.mapIso r.zero.some
  let := r.simple
  let := (p.monoidal_of_levels unit r.oneNew r.apart r.cover).some
  let t := d.extendIso E.functor F (fun i => (w i).some ≪≫ (lines i).some.symm)
  exact ⟨Functor.Monoidal.transport t⟩

omit g in
/-- For a label-preserving linear functor, the only obstruction to strong
monoidality is a different loop scalar on the fundamental object. -/
theorem monoidal_iff_loop {b : ℂ} (g' : η_ Y Y ≫ ε_ Y Y = b • 𝟙 (𝟙_ D))
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
    (lines : ∀ i, Nonempty (F.obj (d.obj i) ≅ e.obj i)) :
    Nonempty F.Monoidal ↔ a = b := by
  constructor
  · rintro ⟨m⟩
    let i : Weight ℓ := ⟨1,by omega⟩
    let u : F.obj X ≅ e.obj i := F.mapIso r.one.some.symm ≪≫ (lines i).some
    obtain ⟨p,hp⟩ := SelfPairing.map F (inferInstance : ExactPairing X X) a h
    obtain ⟨p',hp'⟩ := SelfPairing.transport u p
    obtain ⟨q,hq⟩ := SelfPairing.transport s.one.some.symm (inferInstance : ExactPairing Y Y)
    have w := SelfPairing.loop_eq p' q (e.scalar_end i)
    let := e.simple_obj 0
    let : Simple (𝟙_ D) := Simple.of_iso s.zero.some.symm
    exact smul_left_injective ℂ (id_nonzero (𝟙_ D))
      ((hp'.trans hp).symm.trans (w.trans (hq.trans g')))
  · rintro rfl
    exact r.monoidal_of_loop s h g' F lines

end SlTwo.Pieri
end CatLib
