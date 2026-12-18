/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:14:42 +08:00
-/
module

public import CatLib.FusionCategory.Braid.EightCopies
public import CatLib.FusionCategory.Braid.TensorMove

/-! # Products of two mutually centralizing systems of blocks -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid.Blocks
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G A : Type u} [Field k] [IsAlgClosed k] [Group G]
    [CommGroup A] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

open Idempotents Limits
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 550000

theorem tensor_nonzero (k : Type u) [Field k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {X Y : C} {p : X ⟶ X} {q : Y ⟶ Y}
    (ip : p ≫ p = p) (iq : q ≫ q = q) (np : p ≠ 0) (nq : q ≠ 0) :
    p ⊗ₘ q ≠ 0 := by
  obtain ⟨P,i,a,ia,ai⟩ := IsIdempotentComplete.idempotents_split X p ip
  obtain ⟨Q,j,b,jb,bj⟩ := IsIdempotentComplete.idempotents_split Y q iq
  have hp := fusionFPDim_pos_of_nonzero k P (fun z => np (ai.symm.trans (by
    rw [z.eq_of_src i 0,comp_zero])))
  have hq := fusionFPDim_pos_of_nonzero k Q (fun z => nq (bj.symm.trans (by
    rw [z.eq_of_src j 0,comp_zero])))
  intro h
  have z : 𝟙 (P ⊗ Q) = 0 := by
    calc
      _ = (i ⊗ₘ j) ≫ (p ⊗ₘ q) ≫ (a ⊗ₘ b) := by
        rw [← ai,← bj,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
          Category.assoc,Category.assoc,ia,jb,Category.comp_id,Category.comp_id,ia,jb,id_tensorHom_id]
      _ = 0 := by rw [h,zero_comp,comp_zero]
  have e := fusionFPDim_of_isZero k ((IsZero.iff_id_eq_zero _).mpr z)
  rw [fusionFPDim_tensor] at e
  exact (mul_pos hp hq).ne' e

def both (b c : A →* A →* kˣ) : A × A →* A × A →* kˣ where
  toFun x := ((b x.1).comp (MonoidHom.fst _ _)) * ((c x.2).comp (MonoidHom.snd _ _))
  map_one' := by ext; simp
  map_mul' x y := by ext; simp; ac_rfl

variable [CharZero k] (B L : Blocks γ A)
local notation "H" => γ.neutralRestriction

omit [CharZero k] in
theorem cut_idem (i : A) : B.cut i ≫ B.cut i = B.cut i := by
  apply Center.ext
  exact (γ.component k C 1).hom_ext (B.idem i)

def tensor (comm : Centralizes ((H).obj B.object) ((H).obj L.object)) :
    Blocks γ (A × A) where
  Y := B.Y ⊗ L.Y
  neutral := γ.neutralCarriers.prop_tensor B.neutral L.neutral
  p i := B.p i.1 ⊗ₘ L.p i.2
  nz i := tensor_nonzero k (B.idem _) (L.idem _) (B.nz _) (L.nz _)
  idem i := by rw [tensorHom_comp_tensorHom,B.idem,L.idem]
  orth i j ne := by
    rw [tensorHom_comp_tensorHom]
    by_cases h : i.1 = j.1
    · rw [L.orth _ _ (show i.2 ≠ j.2 from fun e => ne (Prod.ext h e))]; simp
    · rw [B.orth _ _ h]; simp
  perm g := (B.perm g).prodCongr (L.perm g)
  one i := Prod.ext (B.one i.1) (L.one i.2)
  move hx i := tensor_move B.Y L.Y _ (B.move hx _) (L.move hx _)
  b := both B.b L.b
  sep i j h := Prod.ext (B.sep _ _ fun l => by simpa [both] using h (l,1))
    (L.sep _ _ fun l => by simpa [both] using h (1,l))
  eigen i j := by
    have e := value_tensor (r := B.b i.1 j.1) (s := L.b i.2 j.2)
      (B.cut_idem i.1) (B.cut_idem j.1) (L.cut_idem i.2) (L.cut_idem j.2)
      comm (B.cut_value _ _) (L.cut_value _ _)
    unfold Value at e
    exact congrArg (fun f => f.f.hom) e

end CatLib.DiagonalBraid.Blocks
