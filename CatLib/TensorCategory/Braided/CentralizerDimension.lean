/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:33:34 +08:00
-/
module

public import CatLib.TensorCategory.Center.SectionCentralizers

/-! # Centralizer dimension and double centralization in finite tensor categories

Shimizu, Theorem 4.9. Apply the factorizable result in the Drinfeld center
to the join of the positive lift of the subcategory and the negative
section. The correction factor is their intersection.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorSubcategory
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C] {S : ObjectProperty C}
    (h : IsTensorSubcategory S)

theorem muger_tensor (C : Type (u+1)) [Category.{u} C] [FiniteTensorCategory k C]
    [BraidedCategory C] : IsTensorSubcategory (braidedCentralizer (⊤ : ObjectProperty C)) :=
  RelativeCenter.centralizer_tensor k (S := ⊤)
    ⟨trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ => ⟨trivial,trivial⟩⟩

/-- Equation (4.5). No assumption on the characteristic or on the
Müger center of the ambient category. -/
theorem centralizer_dimension :
    h.fpDimension k * (RelativeCenter.centralizer_tensor k h).fpDimension k =
      globalFPDim k C * (h.meet k (muger_tensor k C)).fpDimension k := by
  let := CentralEnd.finiteTensor k C
  let a := positivePart_tensor k h
  let b := negativePart_tensor k C
  let j := a.join k b
  let z := RelativeCenter.centralizer_tensor k h
  let i := h.meet k (muger_tensor k C)
  obtain ⟨P,c,t,T,_,e⟩ := exists_factorizable_center k C
  have dj : j.fpDimension k * z.fpDimension k = globalFPDim k C ^ 2 := by
    have eq := RelativeCenter.centralizer_dimension k j T e
    rw [fpDimension_congr k _ (positivePart_tensor k z) (section_join_centralizer k h),
      positivePart_dim,CentralEnd.globalFPDim_center] at eq
    exact eq
  have di : j.fpDimension k * i.fpDimension k = h.fpDimension k * globalFPDim k C := by
    have eq := a.join_dimension k b
    rw [fpDimension_congr k (a.meet k b) (positivePart_tensor k i) (section_intersection k S),
      positivePart_dim] at eq
    exact eq.trans (congrArg₂ (· * ·) (positivePart_dim k h) (negativePart_dim k C))
  apply mul_right_cancel₀ (QuasiTensorStructure.global_dimension_pos (D := C) k).ne'
  calc
    _ = (h.fpDimension k * globalFPDim k C) * z.fpDimension k := mul_right_comm ..
    _ = (j.fpDimension k * z.fpDimension k) * i.fpDimension k := by rw [← di,mul_right_comm]
    _ = _ := by rw [dj,pow_two,mul_right_comm]

include h in
/-- Equation (4.6). The right-hand side is precisely the least full
tensor subcategory containing S and the Müger center. -/
theorem double_centralizer :
    braidedCentralizer (braidedCentralizer S) = tensorJoin S (braidedCentralizer ⊤) := by
  let a := RelativeCenter.centralizer_tensor k h
  let b := RelativeCenter.centralizer_tensor k a
  let m := muger_tensor k C
  let j := h.join k m
  let i := h.meet k m
  have le := join_le k b (le_doubleCentralizer S) (braidedCentralizer_antitone le_top)
  apply ((j.fpDimension_inclusion k b le).2.mp ?_).symm
  have t : braidedCentralizer S ⊓ braidedCentralizer ⊤ = braidedCentralizer ⊤ :=
    inf_eq_right.mpr (braidedCentralizer_antitone le_top)
  have d : a.fpDimension k * b.fpDimension k = globalFPDim k C * m.fpDimension k :=
    (a.centralizer_dimension k).trans
      (congrArg (globalFPDim k C * ·) ((a.meet k m).fpDimension_congr k m t))
  have p : h.fpDimension k * a.fpDimension k = globalFPDim k C * i.fpDimension k :=
    h.centralizer_dimension k
  have q : j.fpDimension k * i.fpDimension k = h.fpDimension k * m.fpDimension k :=
    h.join_dimension k m
  apply mul_left_cancel₀ (a.fpDimension_pos k).ne'
  rw [d]
  apply mul_right_cancel₀ (i.fpDimension_pos k).ne'
  rw [mul_assoc,q,← mul_assoc,mul_comm (a.fpDimension k),p,mul_right_comm]

end CatLib.IsTensorSubcategory
