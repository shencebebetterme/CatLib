/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:59:32 +08:00
-/
module

public import CatLib.Models.IzumiXu.Product
public import CatLib.FusionCategory.FusionMultiplicity.Supported.Algebra

/-! # Diagonal order-three algebra and its fixed-line bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Diagonal
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open FusionMultiplicity Rules.Supported Coeff

def diag (a : Group) : I := (g a,.grp a)
def Y : I := (3,.duality)
def S : Set I := Set.range diag
def T : Set I := fun i => Y = i

abbrev Single (a b c : I) : Prop :=
  ∀ d i, jointRules.allows a b d i ↔ d = c ∧ i = jointRules.unitSlot

theorem gg : ∀ a b, Single (diag a) (diag b) (diag (a+b)) := by decide +kernel
theorem gy : ∀ a, Single (diag a) Y Y := by decide +kernel
theorem yg : ∀ a, Single Y (diag a) Y := by decide +kernel

def path (a : I) : Path I M := (a,jointRules.unitSlot,jointRules.unitSlot)

theorem single {a b c e m n : I}
    (p : Single a b m) (q : Single b c n) (r : Single m c e) (s : Single a n e)
    (f : joint.F a b c e (path m) (path n) = 1) :
    ∀ d x, jointRules.leftValid a b c d x →
      ∃ y, jointRules.rightValid a b c d y ∧ joint.F a b c d x y = 1 ∧
        ∀ z, jointRules.rightValid a b c d z → z = y := by
  rintro d ⟨j,u,v⟩ h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨rfl,rfl⟩ := (p j u).mp h1
  obtain ⟨rfl,rfl⟩ := (r d v).mp h2
  refine ⟨path n,Bool.and_eq_true_iff.mpr ⟨(q _ _).mpr ⟨rfl,rfl⟩,
    (s _ _).mpr ⟨rfl,rfl⟩⟩,f,?_⟩
  rintro ⟨l,i,k⟩ hz
  obtain ⟨h3,h4⟩ := Bool.and_eq_true_iff.mp hz
  obtain ⟨rfl,rfl⟩ := (q l i).mp h3
  obtain ⟨_,rfl⟩ := (s d k).mp h4
  rfl

theorem scale_one {a b c d e f : Label}
    (h : (channels .three).supported (symbols .three).numerator a b c d (e,0,0) (f,0,0) = scale) :
    (recoupling .three).F a b c d (e,0,0) (f,0,0) = 1 := by
  change (channels .three).supported (F .three) _ _ _ _ _ _ = _
  unfold F
  rw [(evaluation .three).forward,h]
  norm_num [scale,value,Coeff.realPart,ground]

theorem groupData : SubgroupData joint S where
  unit := ⟨0,rfl⟩
  closed := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ d i h
    exact ⟨a+b,((gg a b d i).mp h).1.symm⟩
  inverse := by
    rintro _ ⟨a,rfl⟩
    exact ⟨diag (-a),⟨_,rfl⟩,(gg a (-a) _ _).mpr ⟨by rw [add_neg_cancel];rfl,rfl⟩⟩
  trivial := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩
    refine single (gg a b) (gg b c) (gg (a+b) c) (by rw [add_assoc];exact gg _ _) ?_
    change (recoupling .three).F (g a) (g b) (g c) (g (a+b+c)) (g (a+b),0,0) (g (b+c),0,0) *
      TambaraYamagami.fSymbol chi tau (.grp a) (.grp b) (.grp c) (.grp (a+b+c)) (.grp (a+b)) (.grp (b+c)) = 1
    simp [TambaraYamagami.fSymbol,add_assoc]
    apply scale_one
    revert a b c
    decide +kernel

def fixed : Bimod groupData.algebra groupData.algebra := by
  apply groupData.bimodule (T:=T)
  · rintro _ ⟨a,rfl⟩ _ (rfl : Y = _) d i h
    exact ((gy a d i).mp h).1.symm
  · rintro _ (rfl : Y = _) _ ⟨a,rfl⟩ d i h
    exact ((yg a d i).mp h).1.symm
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _ (rfl : Y = _)
    refine single (gg a b) (gy b) (gy _) (gy _) ?_
    change (recoupling .three).F (g a) (g b) 3 3 (g (a+b),0,0) (3,0,0) *
      TambaraYamagami.fSymbol chi tau (.grp a) (.grp b) .duality .duality (.grp (a+b)) .duality = 1
    simp [TambaraYamagami.fSymbol]
    apply scale_one
    revert a b
    decide +kernel
  · rintro _ (rfl : Y = _) _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    refine single (yg a) (gg a b) (yg _) (yg _) ?_
    change (recoupling .three).F 3 (g a) (g b) 3 (3,0,0) (g (a+b),0,0) *
      TambaraYamagami.fSymbol chi tau .duality (.grp a) (.grp b) .duality .duality (.grp (a+b)) = 1
    simp [TambaraYamagami.fSymbol]
    apply scale_one
    revert a b
    decide +kernel
  · rintro _ ⟨a,rfl⟩ _ (rfl : Y = _) _ ⟨b,rfl⟩
    refine single (gy a) (yg b) (yg _) (gy _) ?_
    change (recoupling .three).F (g a) 3 (g b) 3 (3,0,0) (3,0,0) *
      TambaraYamagami.fSymbol chi tau (.grp a) .duality (.grp b) .duality .duality .duality = 1
    simpa [TambaraYamagami.fSymbol] using cancel a b

end CatLib.IzumiXu.Diagonal
