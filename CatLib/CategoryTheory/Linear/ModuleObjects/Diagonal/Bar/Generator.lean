/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:57:30 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Regular


/-! # The unit in the tensor of regular modules determines every natural map
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)

variable {n : ℕ}

theorem carrier_pair (a : H) (p : power k H n) :
    carrier k H (n+1) (pair a p) = a ⊗ₜ[k] (carrier k H n p) :=
  TensorProduct.congr_tmul _ _ _ _

theorem action_vector (p : power k H n) :
    (action (regulars k H n) p).asHom.hom (vector k H n) = carrier k H n p := by
  induction n with
  | zero =>
    change (show k from p) * 1 = _
    exact mul_one _
  | succ n ih =>
    induction p using induction with
    | on_pair a p =>
      rw [action_pair, vector_succ, carrier_pair]
      change TensorProduct.map ((regular k H).ρ a).asHom.hom
        (action (regulars k H n) p).asHom.hom ((1 : H) ⊗ₜ[k] vector k H n) = _
      rw [TensorProduct.map_tmul, regular_apply, mul_one, ih]
    | on_add p q hp hq =>
      rw [map_add, End.add_asHom, ModuleCat.hom_add, LinearMap.add_apply, hp, hq, map_add]

theorem word_map {X Y : Fin (n+1) → 𝒞} (f : X ⟶ Y) (x : (X 0).obj)
    (y : (word (fun i => X i.succ)).obj) :
    ((evaluated U (n+1)).map f).hom (x ⊗ₜ[k] y) = (hom (f 0)).hom x ⊗ₜ[k]
      ((evaluated U n).map (show (fun i : Fin n => X i.succ) ⟶
        (fun i => Y i.succ) from fun i => f i.succ)).hom y :=
  TensorProduct.map_tmul _ _ _ _

/-- The images of the regular generator span, with no finite generation
or projectivity assumptions on a tuple of modules. -/
theorem generated (X : Fin n → 𝒞) {V : Type u} [AddCommGroup V] [Module k V]
    {s t : (word X).obj →ₗ[k] V}
    (e : ∀ f : regulars k H n ⟶ X,
      s (((evaluated U n).map f).hom (vector k H n)) =
      t (((evaluated U n).map f).hom (vector k H n))) : s = t := by
  induction n with
  | zero =>
    change k →ₗ[k] V at s t
    have h : s (1 : k) = t (1 : k) := e (fun i => Fin.elim0 i)
    apply LinearMap.ext
    intro x
    rw [← mul_one x, ← smul_eq_mul, map_smul, map_smul, h]
  | succ n ih =>
    let Y : Fin n → 𝒞 := fun i => X i.succ
    apply TensorProduct.ext' (M := (X 0).obj) (N := (word Y).obj)
    intro x y
    let i := TensorProduct.mk k (X 0).obj (word Y).obj x
    suffices p : s.comp i = t.comp i from LinearMap.congr_fun p y
    apply ih Y
    intro g
    let f : regulars k H (n+1) ⟶ X :=
      Fin.cons (α := fun j => regular k H ⟶ X j) (fromReg (X 0) x) g
    have h := e f
    rw [vector_succ, word_map] at h
    change s ((hom (fromReg (X 0) x)).hom (1 : H) ⊗ₜ[k]
      ((evaluated U n).map g).hom (vector k H n)) =
      t ((hom (fromReg (X 0) x)).hom (1 : H) ⊗ₜ[k]
        ((evaluated U n).map g).hom (vector k H n)) at h
    rw [fromReg_one] at h
    exact h

end CatLib.ModuleObjects.Diagonal.Bar
