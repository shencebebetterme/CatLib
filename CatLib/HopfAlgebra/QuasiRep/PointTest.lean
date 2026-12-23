/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:11:27 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.CoordinateCocycle

/-! # Testing a regular group scheme cocycle on universal points -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open TensorProduct QuasiBialgebra QuasiBialgebra.Character WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 250000
universe u
variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
local notation "Δ" => Coalgebra.comul (R:=k) (A:=H)
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "T₄" => H ⊗[k] (H ⊗[k] (H ⊗[k] H))

private theorem factor {R X : Type u} [CommRing R] [Algebra k R] [CommRing X] [Algebra k X]
    (f : (H ⊗[k] X) →ₐ[k] R) :
    ∃ (a : WithConv (H →ₐ[k] R)) (b : X →ₐ[k] R),
      f = Algebra.TensorProduct.lift a.ofConv b (fun _ _ => Commute.all _ _) := by
  refine ⟨toConv (f.comp Algebra.TensorProduct.includeLeft),
    f.comp Algebra.TensorProduct.includeRight,?_⟩
  ext x <;> simp

theorem point₂ {x y : T₂} (e : ∀ a b : WithConv (H →ₐ[k] (T₂)), eval₂ a b x = eval₂ a b y) :
    x = y := by
  obtain ⟨a,b,h⟩ := factor (AlgHom.id k (T₂))
  change AlgHom.id k (T₂) x = AlgHom.id k (T₂) y
  rw [h]
  exact e a (toConv b)

theorem point₃ {x y : T₃} (e : ∀ a b c : WithConv (H →ₐ[k] (T₃)),
    eval₃ a b c x = eval₃ a b c y) : x = y := by
  obtain ⟨a,f,h⟩ := factor (AlgHom.id k (T₃))
  obtain ⟨b,c,t⟩ := factor f
  change AlgHom.id k (T₃) x = AlgHom.id k (T₃) y
  rw [h,t]
  exact e a b (toConv c)

theorem point₄ {x y : T₄} (e : ∀ a b c d : WithConv (H →ₐ[k] (T₄)),
    eval₄ (R:=T₄) a b c d x = eval₄ (R:=T₄) a b c d y) : x = y := by
  obtain ⟨a,f,h⟩ := factor (H:=H) (X:=T₃) (R:=T₄) (AlgHom.id k (T₄))
  obtain ⟨b,g,t⟩ := factor (H:=H) (X:=T₂) (R:=T₄) f
  obtain ⟨c,d,v⟩ := factor (H:=H) (X:=H) (R:=T₄) g
  change AlgHom.id k (T₄) x = AlgHom.id k (T₄) y
  rw [h,t,v]
  exact e a b c (toConv d)

private theorem faces (φ : (T₃)ˣ) {R : Type u} [CommRing R] [Bialgebra k R]
    (pent : IsAssociatorCocycle (pointValues (R:=R) φ)) (a b c d : WithConv (H →ₐ[k] R)) :
    eval₄ a b c d (((Δ).lTensor H |>.lTensor H) φ.val * deltaFirst (Δ) φ.val) =
      eval₄ a b c d ((1:H) ⊗ₜ[k] φ.val * deltaMiddle (Δ) φ.val * appendOne φ.val) := by
  have eq := congrArg Units.val (pent a b c d)
  simp only [Units.val_mul,pointValues_val] at eq
  simp only [map_mul, first, middle, last, append, four, map_one, one_mul]
  exact (mul_comm _ _).trans (eq.trans (by ac_rfl))

/-- The cocycle equation on points over the fourfold coordinate ring
and the middle unit equation over the twofold ring suffice. -/
def ofPoints (φ : (T₃)ˣ) (pent : ∀ (R : Type u) [CommRing R] [Bialgebra k R],
    IsAssociatorCocycle (pointValues (R:=R) φ))
    (unit : ∀ a b : WithConv (H →ₐ[k] (T₂)), pointValues φ a 1 b = 1) : CoordinateCocycle k H where
  val := φ
  pentagon := by
    apply point₄
    intro a b c d
    let : Bialgebra k (T₃) := TensorProduct.instBialgebra k k H (T₂)
    let : Bialgebra k (T₄) := TensorProduct.instBialgebra k k H (T₃)
    exact faces φ (R:=T₄) (pent (T₄)) a b c d
  normalized := by
    apply point₂
    intro a b
    exact (counit a b φ.val).trans ((congrArg Units.val (unit a b)).trans (map_one _).symm)

end CatLib.CoordinateCocycle
