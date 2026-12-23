/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:01:36 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Induction
public import CatLib.FusionCategory.FiniteDepth.FreeSummands
public import CatLib.OperatorAlgebra.Subfactor.FiniteDepth

/-! # Odd vertices as simple mixed bimodules -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open CategoryTheory Category MonoidalCategory ModuleEilenbergWatts FiniteDepth LinearFamilyEquiv
open scoped ModuleCat Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
    [Algebra ℂ N] [Algebra ℂ M] (P : Inclusion N M)
    {X : CentralBimodule ℂ N}

namespace Inclusion

def induceFunctor : CentralBimodule ℂ N ⥤ Mixed ℂ N M :=
  let J : RightExactEnd ℂ N ⥤ FreeComparison.Image ℂ P.res := {
    obj := fun H => H
    map := fun f => InducedCategory.homMk (Functor.whiskerLeft P.res f.hom)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  tensorFunctor ℂ N ⋙ J ⋙ FreeComparison.coefficient ℂ P.res

/-- Simple N–M summands of X raised to the nth power and then tensored
on the right with the N–M bimodule M, for arbitrary n. -/
def Odd (X : CentralBimodule ℂ N) : Set (Skeleton (Mixed ℂ N M)) :=
  Classes ℂ (fun n => P.induce (tensorPowerObject X n))

/-- Inducing all summands gives exactly the same odd vertices as
inducing the powers themselves. -/
theorem odd_classes {Y : CentralBimodule ℂ N} (u : X ≅ Y) :
    Classes ℂ (fun Z : Part Y => P.induce Z.obj) = P.Odd X := by
  ext v
  constructor
  · rintro ⟨Z,W,⟨r⟩,s,w⟩
    obtain ⟨n,⟨p⟩⟩ := Z.property
    let q := p.trans (Retract.ofIso (tensorPowerCongr u n).symm)
    exact ⟨n,W,⟨r.trans (q.map P.induceFunctor)⟩,s,w⟩
  · rintro ⟨n,W,⟨r⟩,s,w⟩
    let q := Retract.ofIso (tensorPowerCongr u n)
    exact ⟨power Y n,W,⟨r.trans (q.map P.induceFunctor)⟩,s,w⟩

def edges (X : CentralBimodule ℂ N) (i : Vertices ℂ X) (j : P.Odd X) : ℕ :=
  Module.finrank ℂ (P.induce ((fromSkeleton _).obj i.val) ⟶ (fromSkeleton _).obj j.val)

theorem edges_eq (i : Vertices ℂ X) (j : P.Odd X) {U : CentralBimodule ℂ N} {V : Mixed ℂ N M}
    (l : toSkeleton U = i.val) (r : toSkeleton V = j.val) :
    P.edges X i j = Module.finrank ℂ (P.induce U ⟶ V) := by
  obtain ⟨f⟩ := toSkeleton_eq_iff.mp l
  obtain ⟨g⟩ := toSkeleton_eq_iff.mp r
  exact (Linear.homCongr ℂ (P.induceFunctor.mapIso f) g).finrank_eq.symm

end Inclusion

namespace Depth
variable {P} {B : Basis P} {I : Type} [Finite I] (D : Depth B I) (u : X ≅ B.canonical)

def oddEquiv :
    letI := D.toSystem.schur.abelian
    letI := D.toSystem.rigid
    letI := D.evenPart
    letI := B.evenAlgebra
    SimpleClass (RightModules (tensorGenerator B.canonical)) ≃ P.Odd X := by
  let := D.toSystem.schur.abelian
  let := D.toSystem.rigid
  let := D.evenPart
  let := B.evenAlgebra
  let e := B.envelopeComparison (fun Y : Part B.canonical => Y)
  exact (freeClasses ℂ _ B.even_separable _ resolves_embedding).trans
    (e.classEquiv.trans (Equiv.subtypeEquivRight (fun v => Set.ext_iff.mp (P.odd_classes u) v)))

def evenEquiv : I ≃ Vertices ℂ X := by
  have h : Vertices ℂ B.canonical = Vertices ℂ X := by
    ext v
    constructor
    · rintro ⟨Z,⟨n,⟨r⟩⟩,s,w⟩
      exact ⟨Z,⟨n,⟨r.trans (Retract.ofIso (tensorPowerCongr u n).symm)⟩⟩,s,w⟩
    · rintro ⟨Z,⟨n,⟨r⟩⟩,s,w⟩
      exact ⟨Z,⟨n,⟨r.trans (Retract.ofIso (tensorPowerCongr u n))⟩⟩,s,w⟩
  exact D.toSystem.vertexEquiv.trans (Equiv.subtypeEquivRight fun v => Set.ext_iff.mp h v)

theorem edge_eq :
    letI := D.toSystem.schur.abelian
    letI := D.toSystem.rigid
    letI := D.evenPart
    letI := B.evenAlgebra
    ∀ (i : I) (j : SimpleClass (RightModules (tensorGenerator B.canonical))),
      incidence ℂ (tensorGenerator B.canonical) (D.toSystem.schur.simpleEquiv i) j =
        P.edges X (D.evenEquiv u i) (D.oddEquiv u j) := by
  let := D.toSystem.schur.abelian
  let := D.toSystem.rigid
  let := D.evenPart
  let := B.evenAlgebra
  intro i j
  let E := B.envelopeComparison (fun Y : Part B.canonical => Y)
  let c := freeClasses ℂ _ B.even_separable _ resolves_embedding
  let V := (fromSkeleton _).obj (D.oddEquiv u j).val
  have t : toSkeleton V = (E.classEquiv (c j)).val := toSkeleton_fromSkeleton_obj _
  have l : toSkeleton (D.toSystem.obj i) = (D.evenEquiv u i).val := rfl
  rw [P.edges_eq _ _ l (show toSkeleton V = _ from toSkeleton_fromSkeleton_obj _)]
  let a := (rightModuleMonad (tensorGenerator B.canonical)).free.mapIso
    (D.toSystem.schur.repIso i)
  exact (Linear.homCongr ℂ a (Iso.refl j.rep)).finrank_eq.trans
    (E.multiplicity (D.toSystem.label i) (c j) rfl t)

end Depth
end CatLib.Subfactor
