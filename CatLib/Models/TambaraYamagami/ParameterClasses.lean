/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:50:39 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.RibbonEquivalence

/-! # Isometry classes of Tambara–Yamagami parameters

Keep the original group, forget the numbering of its elements. The
relations below allow all additive automorphisms. Braiding isometries
must carry the refinement and its chosen Gauss root as well. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Standard tensor parameters on a specified group. -/
structure TensorData (A : Type) [AddCommGroup A] [Fintype A] where
  χ : A → A → ℂˣ
  τ : ℂ
  pair : IsParameterPair χ τ

attribute [instance] TensorData.pair

/-- Standard tensor parameters with an exchange. -/
structure BraidedData (A : Type) [AddCommGroup A] [Fintype A] extends TensorData A where
  exchange : BraidingParameter χ τ

variable {A : Type} [AddCommGroup A] [Fintype A]

namespace TensorData
variable (A)

/-- Change of group basis on tensor parameters. -/
def isometry : Setoid (TensorData A) where
  r P Q := Nonempty (ParameterIso P.χ P.τ Q.χ Q.τ)
  iseqv :=
    ⟨fun P => ⟨.refl P.χ P.τ⟩,fun ⟨i⟩ => ⟨i.symm⟩,fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

abbrev Classes := Quotient (isometry A)

variable {A}
def orbit (P : TensorData A) : Classes A := Quotient.mk _ P

theorem orbit_eq_iff (P Q : TensorData A) :
    P.orbit = Q.orbit ↔ Nonempty (ParameterIso P.χ P.τ Q.χ Q.τ) := Quotient.eq

end TensorData

namespace BraidedData
variable (A)

/-- Simultaneous change of group basis on the tensor and exchange data. -/
def isometry : Setoid (BraidedData A) where
  r P Q := Nonempty (BraidingIso P.exchange Q.exchange)
  iseqv := by
    constructor
    · intro P
      exact ⟨⟨.refl _ _,fun _ => rfl,rfl⟩⟩
    · rintro P Q ⟨i⟩
      refine ⟨⟨i.toParameterIso.symm,fun a => ?_,i.map_root.symm⟩⟩
      simpa [ParameterIso.symm] using (i.map_q (i.equiv.symm a)).symm
    · rintro P Q R ⟨i⟩ ⟨j⟩
      exact ⟨⟨i.toParameterIso.trans j.toParameterIso,
        fun a => (j.map_q _).trans (i.map_q a),j.map_root.trans i.map_root⟩⟩

abbrev Classes := Quotient (isometry A)

variable {A}
def orbit (P : BraidedData A) : Classes A := Quotient.mk _ P

theorem orbit_eq_iff (P Q : BraidedData A) :
    P.orbit = Q.orbit ↔ Nonempty (BraidingIso P.exchange Q.exchange) := Quotient.eq

/-- The underlying tensor isometry class of an exchange. -/
def forget : Classes A → TensorData.Classes A :=
  Quotient.map toTensorData (fun _ _ ⟨i⟩ => ⟨i.toParameterIso⟩)

theorem forget_orbit (P : BraidedData A) : forget P.orbit = P.toTensorData.orbit := rfl

theorem forget_surjective (h : ∀ a : A, a+a=0) :
    Function.Surjective (forget (A:=A)) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ P =>
    obtain ⟨p⟩ := (BraidingParameter.nonempty_iff (χ:=P.χ) (τ:=P.τ)).mpr h
    exact ⟨(BraidedData.mk P p).orbit,rfl⟩

end BraidedData

namespace NormalBasis
variable [DecidableEq A] {C : Type*} [CategoryTheory.Category C] [FusionCategory ℂ C]
    (P : NormalBasis A C)

def tensorData : TensorData A := ⟨P.χ,P.τ,P.pair⟩

def braidedData [BraidedCategory C] : BraidedData A := ⟨P.tensorData,P.parameter⟩

end NormalBasis

end CatLib.TambaraYamagami
