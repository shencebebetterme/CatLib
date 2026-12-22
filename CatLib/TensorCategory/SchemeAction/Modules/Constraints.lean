/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:05:41 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Evaluation

/-! # The associator and unit comparison of the module action -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

def identify (P : Points V (s.op X)) : s.act V X ≅ P.obj where
  hom := P.lift (s.ev V X) (fun h v => s.ev_comm v h)
  inv := (s.space V X).lift P.eval P.comm
  hom_inv_id := by
    apply (s.space V X).ext
    intro v
    rw [assoc,Points.lift_eval,Points.lift_eval,id_comp]
  inv_hom_id := by
    apply P.ext
    intro v
    rw [assoc,Points.lift_eval,Points.lift_eval,id_comp]

@[reassoc] theorem identify_inv (P : Points V (s.op X)) (v : V.V) :
    (s.identify P).inv ≫ s.ev V X v = P.eval v :=
  (s.space V X).lift_eval P.eval P.comm v

def atOne (X : D) : Points (unit k H) (s.op X) where
  obj := X
  eval := (LinearMap.id : k →ₗ[k] k).smulRight (T.η.app X)
  comm h v := by
    change k at v
    change (Coalgebra.counit (R := k) h * (v : k)) • T.η.app X = (v • T.η.app X) ≫ s.op X h
    rw [Linear.smul_comp,s.identity,smul_smul,mul_comm]
  universal {Y} b hb := by
    let c : k →ₗ[k] (Y ⟶ T.obj X) := b
    have r (h : H) : c 1 ≫ s.op X h = Coalgebra.counit (R := k) h • c 1 := by
      refine (hb h (1 : k)).symm.trans ?_
      exact map_smul c (Coalgebra.counit (R := k) h) (1 : k)
    obtain ⟨m,e,q⟩ := s.section_one X Y (c 1) r
    refine ⟨m,?_,fun z a => q z ?_⟩
    · intro v
      change k at v
      change m ≫ (v • T.η.app X) = c v
      rw [Linear.comp_smul,e,← map_smul,smul_eq_mul,mul_one]
    · have w := a (1 : k)
      change z ≫ ((1 : k) • T.η.app X) = c 1 at w
      rwa [one_smul] at w

abbrev unitor (X : D) : s.act (𝟙_ (FiniteModuleRep k H)) X ≅ X := s.identify (s.atOne X)

@[reassoc] theorem unitor_inv (X : D) (r : k) :
    (s.unitor X).inv ≫ s.ev (𝟙_ (FiniteModuleRep k H)) X r = r • T.η.app X :=
  s.identify_inv (s.atOne X) r

variable [FiniteAbelianCategory k D]

abbrev distributor (V W : FiniteModuleRep k H) (X : D) :
    s.act (V ⊗ W) X ≅ s.act V (s.act W X) :=
  s.identify (s.together (s.space W X) (s.space V _))

@[reassoc] theorem distributor_inv (v : V.V) (w : W.V) :
    (s.distributor V W X).inv ≫ s.ev (V ⊗ W) X (v ⊗ₜ[k] w) =
    s.ev V (s.act W X) v ≫ T.map (s.ev W X w) ≫ T.μ.app X :=
  s.identify_inv (s.together (s.space W X) (s.space V _)) (v ⊗ₜ[k] w)

end Family
end SchemeAction
end CatLib