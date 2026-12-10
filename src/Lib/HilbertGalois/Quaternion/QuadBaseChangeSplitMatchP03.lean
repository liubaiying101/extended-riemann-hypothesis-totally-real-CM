module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP02
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Lemma
import Lib.HilbertModularForms.Analytic.Forms
import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
  WithZeroTopology
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCS

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [Algebra F New.Ω] in
lemma regular_doubleCoset_finite (v : New.FinPlace F)
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_open : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (δ : GL (Fin 2) (New.LocField v))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    (C : Set (GL (Fin 2) (New.LocField v))) (hC : IsCompact C) :
    Set.Finite {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _) |
      q.out⁻¹ * δ * q.out ∈ C} := by
  by_cases hsplit : ∃ lam₁ : New.LocField v,
      lam₁ ^ 2 - (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace * lam₁ + (δ.det : New.LocField v) = 0
  · obtain ⟨lam₁, hlam₁⟩ := hsplit
    exact regular_doubleCoset_finite_split F v K_v hK_open δ hreg C hC lam₁ hlam₁
  · exact regular_doubleCoset_finite_nonsplit F v K_v hK_open δ hreg C hC hsplit

end Lib.HilbertGalois.QBCS
