/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:04:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SharpBoundary

/-! # A rank drop for two commuting short twist differences

If the product loses only one dimension from each image, its kernel
is both of the enlarged kernels at the common mark. The opposite
packet forces that kernel to be the entire space.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def imageDim (A : End ℂ V) := finrank ℂ (LinearMap.range A)

theorem enlarged_of_drop {A P : End ℂ V} {u : V} (hit : A u ≠ 0) (fix : P u = 0)
    (sub : LinearMap.ker A ≤ LinearMap.ker P) (small : imageDim A ≤ imageDim P + 1) :
    LinearMap.ker P = LinearMap.ker A ⊔ Submodule.span ℂ {u} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le sub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr fix)))
  have := LinearMap.finrank_range_add_finrank_ker P
  have := LinearMap.finrank_range_add_finrank_ker A
  unfold imageDim at small
  rw [Submodule.finrank_sup_span_singleton (show u ∉ LinearMap.ker A from hit)]
  omega

omit [FiniteDimensional ℂ V] in
theorem imageDim_eq {A : End ℂ V} {P : End ℂ (V × ℂ)} {x : V}
    (fix : P (x,1) = 0) (lin : ∀ u, P (u,0) = (A u,0)) : imageDim P = imageDim A := by
  let f : LinearMap.range A →ₗ[ℂ] LinearMap.range P :=
    ((LinearMap.inl ℂ V ℂ).comp (LinearMap.range A).subtype).codRestrict _ (by
      rintro ⟨_,u,rfl⟩
      exact ⟨(u,0),lin u⟩)
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
  have sur : Function.Surjective f := by
    rintro ⟨_,⟨y,c⟩,rfl⟩
    refine ⟨⟨_,y-c • x,rfl⟩,Subtype.ext ?_⟩
    change (A (y-c • x),0) = P (y,c)
    rw [← lin,show (y-c • x,(0 : ℂ)) = (y,c) - c • (x,(1 : ℂ)) by ext <;> simp,
      map_sub,map_smul,fix,smul_zero,sub_zero]
  exact (LinearEquiv.ofBijective f ⟨inj,sur⟩).finrank_eq.symm
end

def ShortProducts {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (orderedMoving (n := n) r 1 S) V) : Prop :=
  ∀ a b c d e : S, Gap a b → Gap b c → Gap c d → Gap d e →
    let A := τ (T c a) - 1
    let C := τ (T c e) - 1
    A*C = 0 ∨ imageDim (A*C) + 2 ≤ max (imageDim A) (imageDim C)

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem short_products (size : 7 ≤ S.card) : ShortProducts B.ρ := by
  intro a b c d e ab bc cd de A C
  by_cases large : imageDim (A*C) + 2 ≤ max (imageDim A) (imageDim C)
  · exact .inr large
  left
  let X := F c a
  let Y := F c e
  have h := ab.lt
  have j := bc.lt
  have k := cd.lt
  have l := de.lt
  have xa : X (v a) ≠ 0 := by unfold X; rw [w.rules.symm]; exact (w.short ab bc).1
  have ye : Y (v e) ≠ 0 := (w.short cd de).2
  have xb : X (v b) = 0 := w.support _ _ _ j.ne h.ne.symm
  have yb : Y (v b) = 0 := w.support _ _ _ j.ne (by grind)
  have fx (u : B) : X (u,0) = (A u,0) := by
    change (B.ρ _ u - (0 : ℂ) • β _,(0 : ℂ)) - (u,0) = (B.ρ _ u - u,0)
    simp
  have fy (u : B) : Y (u,0) = (C u,0) := by
    change (B.ρ _ u - (0 : ℂ) • β _,(0 : ℂ)) - (u,0) = (B.ρ _ u - u,0)
    simp
  have prod (u : B) : (X*Y) (u,0) = ((A*C) u,0) := by rw [End.mul_apply,fy,fx]; rfl
  have z : (X*Y) (v b) = 0 := by rw [End.mul_apply,yb,map_zero]
  rw [← imageDim_eq xb fx,← imageDim_eq yb fy,← imageDim_eq z prod] at large
  have comm : X*Y = Y*X := (w.rules.touch c a e).eq
  have left := enlarged_of_drop (P := X*Y) xa
    (by rw [End.mul_apply,show Y (v a) = 0 from w.support c e a (by grind) (by grind),map_zero])
    (by intro u hu; rw [comm]; change Y (X u) = 0; rw [show X u = 0 from hu,map_zero]) (by omega)
  have right := enlarged_of_drop (P := X*Y) ye
    (by rw [comm,End.mul_apply,show X (v e) = 0 from w.support c a e (by grind) (by grind),map_zero])
    (by intro u hu; change X (Y u) = 0; rw [show Y u = 0 from hu,map_zero]) (by omega)
  obtain ⟨p,q,g,out⟩ := outside_five size ab bc cd de
  have top := w.opposite_top ab bc cd de g out left right
  apply LinearMap.ext
  intro u
  have eq : (X*Y) (u,0) = 0 := show (u,(0 : ℂ)) ∈ LinearMap.ker (X*Y) by rw [top]; trivial
  exact congrArg Prod.fst ((prod u).symm.trans eq)

end WindowWitness
end CatLib.Frobenius.External.Chord
