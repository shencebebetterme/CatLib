/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:22:10 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.NearGroup
public import CatLib.Models.IzumiXu.Category
public import CatLib.FusionRing.Table.NearGroup

/-! # Proposition A.4.1 and comparison with the recoupling model

We identify the entire table of simple tensor multiplicities. This
comparison makes no assertion about equivalence of associators.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096
attribute [local instance] comm ixFusion localFusion ixRigid localRigid X_simple
open Finset

def groupIndex : Z₃ ↪ Fin 4 := ⟨fun a => Fin.castSucc (n:=3) a.toAdd,
  fun a b h => by exact congrArg Multiplicative.ofAdd (Fin.castSucc_injective _ h)⟩

theorem cases (i : Fin 4) : i = 3 ∨ ∃ a : Z₃, i = groupIndex a := by
  refine Fin.lastCases (Or.inl rfl) (fun a => Or.inr ⟨Multiplicative.ofAdd a,rfl⟩) i

def ixLabels : Fin 4 ≃ SimpleClass IX := by
  let f : Fin 4 → SimpleClass IX := Fin.lastCases exceptional
    (fun a => image (Multiplicative.ofAdd a))
  have last : f 3 = exceptional := Fin.lastCases_last ..
  have idx (a : Z₃) : f (groupIndex a) = image a :=
    Fin.lastCases_castSucc (n:=3) a.toAdd
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    rcases cases i with rfl|⟨a,rfl⟩ <;> rcases cases j with rfl|⟨b,rfl⟩
    · rfl
    · rw [last,idx] at h; exact False.elim (image_ne b h.symm)
    · rw [idx,last] at h; exact False.elim (image_ne a h)
    · rw [idx,idx] at h; exact congrArg groupIndex (image_injective h)
  · intro i
    by_cases t : i = exceptional
    · exact ⟨3,last.trans t.symm⟩
    obtain ⟨a,rfl⟩ := cover i t
    exact ⟨_,idx a⟩

theorem ix_last : ixLabels 3 = exceptional := by
  change Fin.lastCases (motive:=fun _ : Fin 4 => SimpleClass IX) exceptional
    (fun a => image (Multiplicative.ofAdd a)) (Fin.last 3) = exceptional
  rw [Fin.lastCases_last]

theorem ix_group (a : Z₃) : ixLabels (groupIndex a) = image a := by
  change Fin.lastCases (motive:=fun _ : Fin 4 => SimpleClass IX) exceptional
    (fun b => image (Multiplicative.ofAdd b)) (Fin.castSucc (n:=3) a.toAdd) = image a
  rw [Fin.lastCases_castSucc]
  rfl

theorem ix_table : categoryTable ℂ ixLabels = IzumiXu.multiplicity := by
  let _ := SimpleClass.fintype ℂ IX
  have one : groupIndex 1 = ixLabels.symm (fusionUnitClass ℂ) := by
    apply ixLabels.injective
    rw [ix_group,image_one,Equiv.apply_symm_apply]
  have out (a) : groupIndex a ≠ 3 := by
    intro h
    exact image_ne a (by rw [←ix_group,h,ix_last])
  have all (i) : i = 3 ∨ ∃ a, groupIndex a = i := by simpa [eq_comm] using cases i
  have mul (a b : Z₃) (i) : categoryTable ℂ ixLabels (groupIndex a) (groupIndex b) i =
      if groupIndex (a*b) = i then 1 else 0 := by
    have e : Nonempty ((ixLabels (groupIndex a)).rep ⊗ (ixLabels (groupIndex b)).rep ≅
        (ixLabels (groupIndex (a*b))).rep) := by simpa only [ix_group] using image_mul a b
    refine (Linear.homCongr ℂ (Iso.refl (ixLabels i).rep) e.some).finrank_eq.trans ?_
    simp [simpleClass_hom_finrank,eq_comm]
  obtain ⟨_,l,r,s⟩ := (categoryTable_laws ℂ ixLabels).nearGroup groupIndex 3 one out all mul
  have k : categoryTable ℂ ixLabels 3 3 3 = 3 := by
    rw [categoryTable,ix_last]
    exact kappa
  have m : ∀ a b i, (if groupIndex (a*b) = i then 1 else 0) =
      IzumiXu.multiplicity (groupIndex a) (groupIndex b) i := by decide +kernel
  have g : ∀ a i, (if 3 = i then 1 else 0) = IzumiXu.multiplicity (groupIndex a) 3 i := by
    decide +kernel
  have h : ∀ b i, (if 3 = i then 1 else 0) = IzumiXu.multiplicity 3 (groupIndex b) i := by
    decide +kernel
  have t : ∀ i, (if i = 3 then 3 else 1) = IzumiXu.multiplicity 3 3 i := by decide +kernel
  funext i j y
  rcases cases i with rfl|⟨a,rfl⟩ <;> rcases cases j with rfl|⟨b,rfl⟩
  · rw [s,k,t]
  · rw [r,h]
  · rw [l,g]
  · rw [mul,m]

theorem comparison : categoryTable ℂ ixLabels = categoryTable ℂ (IzumiXu.labels .three) := by
  rw [ix_table]
  exact funext fun i => funext fun j => funext fun k => (IzumiXu.table .three i j k).symm

end CatLib.WZW.ExceptionalThree
