/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:23:27 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairFlatten
public import CatLib.FusionCategory.ModularHeight.IsingExtension
public import CatLib.FusionCategory.ModularHeight.BlockRank

/-! # The four ambient rows of the two-step Ising construction -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight.IsingExtension
open CategoryTheory MonoidalCategory Limits FusionCenter LocalModules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

variable {X Y Z : Witt.Model ℂ} {a b c d : ℂ}
    (x : IsingExtension X a b) (y : IsingExtension Y c d) (p : Witt.Product X Y Z)

abbrev paired (V : X.C) (W : Y.C) := p.F.obj V ⊗ p.G.obj W

/-- In the ambient pair, each odd row is the same single external tensor. -/
def table : Fin 4 → Z.C :=
  ![paired p x.K y.K ⊞ paired p x.F.f.obj.A y.F.f.obj.A,
    paired p x.F.s.obj.A y.F.s.obj.A,
    paired p x.F.f.obj.A y.K ⊞ paired p x.K y.F.f.obj.A,
    paired p x.F.s.obj.A y.F.s.obj.A]

/-- Condense both vacuum algebras, form the local diagonal boson, and
flatten its action. The carrier formula survives both equivalences. -/
def pairRows (h : b*d = Ising.ζ ^ 2) : IsingRows Z (table x y p) := by
  let u := p.condenseBoth x.K x.hK y.K y.hK
  letI := x.hK.1.1
  letI := y.hK.1.1
  letI := u.hL.1.1
  letI := braidedFusion ℂ x.K x.hK
  letI := braidedFusion ℂ y.K y.hK
  letI := braidedFusion ℂ u.L.X u.hL
  letI := (braidedFusion ℂ u.L.X u.hL).rigid
  letI : u.q.F.Monoidal := u.q.brF.toMonoidal
  letI : u.q.G.Monoidal := u.q.brG.toMonoidal
  let U := forget u.L.X
  let l := 𝟙_ (LocalModules x.K)
  let m := 𝟙_ (LocalModules y.K)
  let P := x.F.pair y.F u.q h
  refine P.flatten (Z := Z) u.L.X u.hL (table x y p) ?_
  let e : U.obj (𝟙_ (LocalModules u.L.X)) ≅ paired p x.K y.K :=
    U.mapIso ((λ_ _).symm ≪≫ asIso ((Functor.Monoidal.εIso u.q.F).hom ⊗ₘ
      (Functor.Monoidal.εIso u.q.G).hom)) ≪≫ u.carrier l m
  let f : U.obj P.f ≅ paired p x.F.f.obj.A y.K :=
    U.mapIso ((ρ_ _).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso u.q.G)) ≪≫
      u.carrier x.F.f m
  let g : U.obj P.g ≅ paired p x.K y.F.f.obj.A :=
    U.mapIso ((λ_ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso u.q.F) _) ≪≫
      u.carrier l y.F.f
  intro i
  fin_cases i
  · exact ⟨U.mapBiprod _ P.J ≪≫ biprod.mapIso e (u.carrier x.F.f y.F.f)⟩
  · exact ⟨u.carrier x.F.s y.F.s⟩
  · exact ⟨U.mapBiprod P.f P.g ≪≫ biprod.mapIso f g⟩
  · exact ⟨u.carrier x.F.s y.F.s⟩

end CatLib.ModularHeight.IsingExtension
