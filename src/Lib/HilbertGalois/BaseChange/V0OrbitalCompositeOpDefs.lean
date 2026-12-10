module

public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef

/-!
# Definitions for `U_{v₀}^{M_{v₀}}`-regularized composite Hecke operators
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0CompositeOpDefs

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

def heckeSupportF_v0 {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (T : List (New.FinPlace F)) : Finset (New.FinPlace F) :=
  open Classical in
  ({v₀, v} : Finset (New.FinPlace F)) ∪ S.Ram_aux.toFinset ∪ T.toFinset

def heckeSupportL_v0 {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (w₁₀ : New.FinPlace L) (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L) :
    Finset (New.FinPlace L) :=
  open Classical in
  ({w₁₀, w_v} : Finset (New.FinPlace L)) ∪ (S.Ram_aux.map S.w_aux).toFinset ∪
    (T.map w_pick).toFinset

def heckeLocalMatF_v0 {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (u : New.FinPlace F) : GL (Fin 2) (New.LocField u) :=
  open Classical in
  if hu0 : u = v₀ then hu0 ▸ TauCeti.diagGL ![New.uniformizer v₀ ^ M_v0, 1]
  else if huv : u = v then huv ▸ TauCeti.diagGL ![x ^ M, 1]
  else if u ∈ S.Ram_aux then TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1]
  else if u ∈ T then g_T u
  else 1

def heckeLocalMatL_v0 {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    (w : New.FinPlace L) : GL (Fin 2) (New.LocField w) :=
  open Classical in
  if hw10 : w = w₁₀ then
    hw10 ▸ TauCeti.diagGL ![Units.map (New.locMap (algebraMap F L) hw₁₀).toMonoidHom
      (New.uniformizer v₀) ^ M_v0, 1]
  else if hwv : w = w_v then hwv ▸ TauCeti.diagGL ![S.x_L ^ M, 1]
  else if hR : w.below F ∈ S.Ram_aux ∧ w = S.w_aux (w.below F) then
    hR.2 ▸ TauCeti.diagGL ![New.uniformizer (S.w_aux (w.below F)) ^ M_aux (w.below F), 1]
  else if w.below F ∈ T ∧ w = w_pick (w.below F) then
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) rfl) (g_T (w.below F))
  else 1

lemma heckeLocalMatF_v0_eq_one_off {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    {v₀ : New.FinPlace F} {M_v0 M : ℕ} {M_aux : New.FinPlace F → ℕ}
    {T : List (New.FinPlace F)} {g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)}
    {u : New.FinPlace F} (hu : u ∉ heckeSupportF_v0 S v₀ T) :
    heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u = 1 := by
  classical
  dsimp only [heckeSupportF_v0] at hu
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    List.mem_toFinset, not_or] at hu
  dsimp only [heckeLocalMatF_v0]
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hu.1.1.1,
    dite_eq_right_iff.mpr fun h ↦ absurd h hu.1.1.2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hu.2]

lemma heckeLocalMatL_v0_eq_one_off {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    {v₀ : New.FinPlace F} {w₁₀ : New.FinPlace L} {hw₁₀ : w₁₀.below F = v₀}
    {M_v0 M : ℕ} {M_aux : New.FinPlace F → ℕ} {T : List (New.FinPlace F)}
    {w_pick : New.FinPlace F → New.FinPlace L}
    {g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)}
    {w : New.FinPlace L} (hw : w ∉ heckeSupportL_v0 S w₁₀ T w_pick) :
    heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T w = 1 := by
  classical
  dsimp only [heckeSupportL_v0] at hw
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    List.mem_toFinset, List.mem_map, not_or] at hw
  dsimp only [heckeLocalMatL_v0]
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hw.1.1.1,
    dite_eq_right_iff.mpr fun h ↦ absurd h hw.1.1.2,
    dite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd ⟨w.below F, h1, h2.symm⟩ hw.1.2,
    ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd ⟨w.below F, h1, h2.symm⟩ hw.2]

lemma heckeLocalMatF_v0_at_v0 {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T v₀ =
      TauCeti.diagGL ![New.uniformizer v₀ ^ M_v0, 1] := by
  classical
  have h0 : v₀ = v₀ := rfl
  unfold heckeLocalMatF_v0
  split_ifs
  rfl

lemma heckeLocalMatF_v0_at_v {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_ne : v₀ ≠ v) (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T v = TauCeti.diagGL ![x ^ M, 1] := by
  classical
  have hv1 : v ≠ v₀ := hv₀_ne.symm
  have hv2 : v = v := rfl
  unfold heckeLocalMatF_v0
  split_ifs <;> first | rfl | contradiction

lemma heckeLocalMatF_v0_at_Ram {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    {u : New.FinPlace F} (hu : u ∈ S.Ram_aux) :
    heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u = TauCeti.diagGL ![S.x_aux u ^ M_aux u, 1] := by
  classical
  have huv0 : u ≠ v₀ := fun h ↦ (S.Ram_aux_props u hu).1 (h ▸ hv₀_S)
  have huv : u ≠ v := fun h ↦ (S.Ram_aux_props u hu).1 (h ▸ Q.v_mem_S)
  unfold heckeLocalMatF_v0
  split_ifs <;> first | rfl | contradiction

lemma heckeLocalMatF_v0_at_T {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S) (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    {u : New.FinPlace F} (hu : u ∈ T) (huS : u ∉ Q.S) (huR : u ∉ S.Ram_aux) :
    heckeLocalMatF_v0 S v₀ M_v0 M M_aux T g_T u = g_T u := by
  classical
  have huv0 : u ≠ v₀ := fun h ↦ huS (h ▸ hv₀_S)
  have huv : u ≠ v := fun h ↦ huS (h ▸ Q.v_mem_S)
  unfold heckeLocalMatF_v0
  split_ifs <;> first | rfl | contradiction

lemma heckeLocalMatL_v0_at_w10 {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T w₁₀ =
      TauCeti.diagGL ![Units.map (New.locMap (algebraMap F L) hw₁₀).toMonoidHom
        (New.uniformizer v₀) ^ M_v0, 1] := by
  classical
  have h0 : w₁₀ = w₁₀ := rfl
  unfold heckeLocalMatL_v0
  split_ifs
  rfl

lemma heckeLocalMatL_v0_at_wv {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀) (hw_ne : w₁₀ ≠ w_v)
    (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u)) :
    heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T w_v =
      TauCeti.diagGL ![S.x_L ^ M, 1] := by
  classical
  have hw1 : w_v ≠ w₁₀ := hw_ne.symm
  have hw2 : w_v = w_v := rfl
  unfold heckeLocalMatL_v0
  split_ifs <;> first | rfl | contradiction

lemma heckeLocalMatL_v0_at_Ram {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    {u : New.FinPlace F} (hu : u ∈ S.Ram_aux) :
    heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T (S.w_aux u) =
      TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1] := by
  classical
  obtain ⟨huS, hwu, _⟩ := S.Ram_aux_props u hu
  have hne1 : S.w_aux u ≠ w₁₀ := fun h ↦ huS (hwu.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw₁₀) ▸ hv₀_S)
  have hne2 : S.w_aux u ≠ w_v := fun h ↦ huS (hwu.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v) ▸ Q.v_mem_S)
  have hcond : (S.w_aux u).below F ∈ S.Ram_aux ∧ S.w_aux u = S.w_aux ((S.w_aux u).below F) :=
    ⟨by rw [hwu]; exact hu, by rw [hwu]⟩
  unfold heckeLocalMatL_v0
  rw [dite_eq_right_of_eq_false (eq_false hne1), dite_eq_right_of_eq_false (eq_false hne2),
    dite_eq_left_of_eq_true (eq_true hcond)]
  have hrec : ∀ (b : New.FinPlace F) (hb : b = u) (h2' : S.w_aux u = S.w_aux b),
      (h2' ▸ TauCeti.diagGL ![New.uniformizer (S.w_aux b) ^ M_aux b, 1] :
        GL (Fin 2) (New.LocField (S.w_aux u))) =
      TauCeti.diagGL ![New.uniformizer (S.w_aux u) ^ M_aux u, 1] := by
    intro b hb h2'; subst hb; rfl
  exact hrec ((S.w_aux u).below F) hwu (of_eq_true (eq_true hcond)).2

lemma heckeLocalMatL_v0_at_T {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
    {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v}
    {x : (New.LocField v)ˣ} (S : TwistedTraceSetup Q p σ w_v hw_v x)
    (v₀ : New.FinPlace F) (hv₀_S : v₀ ∈ Q.S)
    (w₁₀ : New.FinPlace L) (hw₁₀ : w₁₀.below F = v₀)
    (M_v0 M : ℕ) (M_aux : New.FinPlace F → ℕ)
    (T : List (New.FinPlace F)) (w_pick : New.FinPlace F → New.FinPlace L)
    (g_T : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u))
    {u : New.FinPlace F} (hu : u ∈ T) (huS : u ∉ Q.S) (huR : u ∉ S.Ram_aux)
    (hwu : (w_pick u).below F = u) :
    heckeLocalMatL_v0 S v₀ w₁₀ hw₁₀ M_v0 M M_aux T w_pick g_T (w_pick u) =
      Matrix.GeneralLinearGroup.map
        (New.locMap (algebraMap F L) (rfl : (w_pick u).below F = (w_pick u).below F))
        (g_T ((w_pick u).below F)) := by
  classical
  have hne1 : w_pick u ≠ w₁₀ := fun h ↦ huS (hwu.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw₁₀) ▸ hv₀_S)
  have hne2 : w_pick u ≠ w_v := fun h ↦ huS (hwu.symm.trans ((congrArg (New.FinPlace.below F) h).trans hw_v) ▸ Q.v_mem_S)
  have hnotR : ¬((w_pick u).below F ∈ S.Ram_aux ∧ w_pick u = S.w_aux ((w_pick u).below F)) :=
    fun ⟨hR, _⟩ ↦ huR (hwu ▸ hR)
  have hT_cond : (w_pick u).below F ∈ T ∧ w_pick u = w_pick ((w_pick u).below F) :=
    ⟨by rw [hwu]; exact hu, by rw [hwu]⟩
  unfold heckeLocalMatL_v0
  split_ifs <;> first | rfl | contradiction

end V0CompositeOpDefs
end Lib.HilbertGalois.BaseChange