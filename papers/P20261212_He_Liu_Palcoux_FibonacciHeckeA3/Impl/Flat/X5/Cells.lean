/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X5.Edge6
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X5.Layout

/-! # From the vertical connection to the X5 algebra coordinates

Start with tensoring on the regular component. Move the cap and
the two trivalent vertices along 0 → 21 → 2 → 22 → 1 → 25 → 4 using their
commutation with the vertical translation.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Flat.X5
open CategoryTheory MonoidalCategory CatLib.Connection
open Horizontal (edge)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

variable {A C : Type*} [Category* A] [FusionCategory ℂ A]
    [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Label → C} {X G : C ⥤ C} [X.Additive] [X.Linear ℂ] [G.Additive] [G.Linear ℂ]
    {χ : G ⋙ X ≅ X ⋙ G} {U : A}
    {g : Vertical V G edge} {h : Connection.Horizontal V X N.d}
    {c : Crossing ℂ h g χ} (disp : Horizontal.Displays c N.D N.E)
    (s : Connection.Basis ℂ V) (r : Connection.Regular ℂ χ (V 0) U)

include disp in
private theorem cap (p : X ⋙ X ⟶ 𝟭 C) (flat : FlatCap χ p)
    (start : h.cap s p 0 = N.cap 0 (K 0) capDen) :
    h.cap s p 4 = N.cap 4 (K 4) capDen := by
  have Q (x v : Label) (e : edge x v) := Network.slide_cap support disp s e p flat
  rw [Q 25 4 (by decide +kernel),
    Q 1 25 (by decide +kernel),
    Q 22 1 (by decide +kernel),
    Q 2 22 (by decide +kernel),
    Q 21 2 (by decide +kernel),
    Q 0 21 (by decide +kernel),
    start,capStep1,capStep2,capStep3,capStep4,capStep5,capStep6]

include disp in
private theorem vertex0 (m : X ⋙ X ⟶ X) (flat : FlatTri χ m)
    (start : h.tri s m 0 = N.vertex 0 (T0 0) den) (z : Label) (hz : z = 0 ∨ z = 4) :
    h.tri s m 4 z = N.vertex 4 (T0 4) den z := by
  have Q (x v : Label) (e : edge x v) := Network.slide_tri support disp s e m flat
  rw [Q 25 4 (by decide +kernel),
    Q 1 25 (by decide +kernel),
    Q 22 1 (by decide +kernel),
    Q 2 22 (by decide +kernel),
    Q 21 2 (by decide +kernel),
    Q 0 21 (by decide +kernel),
    start,tri0Step1,tri0Step2,tri0Step3,tri0Step4,tri0Step5,tri0Step6 z hz]

include disp in
private theorem vertex1 (m : X ⋙ X ⟶ X) (flat : FlatTri χ m)
    (start : h.tri s m 0 = N.vertex 0 (T1 0) den) (z : Label) (hz : z = 0 ∨ z = 4) :
    h.tri s m 4 z = N.vertex 4 (T1 4) den z := by
  have Q (x v : Label) (e : edge x v) := Network.slide_tri support disp s e m flat
  rw [Q 25 4 (by decide +kernel),
    Q 1 25 (by decide +kernel),
    Q 22 1 (by decide +kernel),
    Q 2 22 (by decide +kernel),
    Q 21 2 (by decide +kernel),
    Q 0 21 (by decide +kernel),
    start,tri1Step1,tri1Step2,tri1Step3,tri1Step4,tri1Step5,tri1Step6 z hz]

include disp s r in
theorem transport : Nonempty (AlgebraX5.Transport U) := by
  let F : PathFrame U AlgebraX5.slot := layout.frame s h r
  have e0 := vertex0 disp s _ (r.flat_mul (F.v (0 : Fin 2)))
    (layout.root_basis s h r (0 : Fin 2) root0)
  have e1 := vertex1 disp s _ (r.flat_mul (F.v (1 : Fin 2)))
    (layout.root_basis s h r (1 : Fin 2) root1)
  refine ⟨⟨F,?_,?_,?_⟩⟩
  · apply F.out.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    have e := cap disp s _ (r.flat_ev (F.cap 1)) (layout.root_cap s h r cap_root)
    erw [Layout.right_cap,e]
    exact cap_entry j
  · intro i
    apply F.toUnit.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    erw [Layout.right_scalar]
    fin_cases i
    · erw [e0 0 (Or.inl rfl)]
      exact scalar0 j
    · erw [e1 0 (Or.inl rfl)]
      exact scalar1 j
  · intro i k
    apply F.out.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    erw [Layout.right_entry]
    fin_cases i
    · erw [e0 4 (Or.inr rfl)]
      exact entry0 j k
    · erw [e1 4 (Or.inr rfl)]
      exact entry1 j k

end CatLib.MoritaClassification.Flat.X5
