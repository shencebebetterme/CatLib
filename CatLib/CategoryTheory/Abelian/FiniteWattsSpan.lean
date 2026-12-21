/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:58:58 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsUnit

/-! # Pure tensors generate the finite bimodule tensor product -/
@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory
universe u
open scoped ModuleCat
variable {k R : Type u} [Field k] [Ring R] [Algebra k R] [FiniteDimensional k R]
    [IsNoetherianRing R] (M N P : FiniteBimodule k R)
local notation "E" => evaluationEquivalence k R
local notation "L" => regular R
local notation "J" => 𝟙_ (FiniteBimodule k R)

theorem pair_span (S : Submodule R (M ⊗ N).V)
    (h : ∀ (x : M.V) (y : N.V), pair M N x y ∈ S) (z : (M ⊗ N).V) : z ∈ S := by
  let Q := FGModuleCat.of R ((M ⊗ N).V ⧸ S)
  let f : (M ⊗ N).V ⟶ Q := FGModuleCat.ofHom S.mkQ
  have w : f = 0 := by
    apply relativePair_ext
    intro y
    rw [comp_zero]
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero S).mpr (h x y)
  exact (Submodule.Quotient.mk_eq_zero S).mp
    (congrArg (fun g : (M ⊗ N).V ⟶ Q => g.hom.hom z) w)

theorem pair_sum (z : (M ⊗ N).V) :
    ∃ l : List (M.V × N.V), (l.map fun t => pair M N t.1 t.2).sum = z := by
  let f (t : M.V × N.V) := pair M N t.1 t.2
  let S : Submodule R (M ⊗ N).V := {
    carrier := {a | ∃ l : List (M.V × N.V), (l.map f).sum = a}
    zero_mem' := ⟨[],rfl⟩
    add_mem' := by
      rintro _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
      exact ⟨l ++ m,by rw [List.map_append,List.sum_append]⟩
    smul_mem' := by
      rintro r _ ⟨l,rfl⟩
      refine ⟨l.map (fun t => (r • t.1,t.2)),?_⟩
      induction l with
      | nil => simp
      | cons t l ih =>
        simp only [List.map_cons,List.sum_cons,smul_add,ih]
        exact congrArg (· + _) (map_smul (relativePair M N t.2).hom.hom r t.1) }
  exact pair_span M N S (fun x y => ⟨[(x,y)],add_zero _⟩) z

end CatLib.FiniteEilenbergWatts
