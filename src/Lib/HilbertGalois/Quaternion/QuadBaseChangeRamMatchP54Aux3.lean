module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP54Aux1
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_w_sum_rel {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (d_Δ : ℕ) {Δ : New.LocField (w.below F)} (hΔ_ne : Δ ≠ 0)
    (δ₀ : GL (Fin 2) (New.LocField (w.below F)))
    (γ_eff : GL (Fin 2) (New.LocField w)) (π : (New.LocField w)ˣ)
    (Pw : GL (Fin 2) (New.LocField w)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop)
    (hsc_Z_F : ∀ c : (New.LocField (w.below F))ˣ,
      Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ Subgroup.centralizer {δ₀})
    (hsc_Z : ∀ c : (New.LocField (w.below F))ˣ,
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) ∈ twistedCentralizer w hwσ γ_eff)
    (hιsc_comm : ∀ (c : (New.LocField (w.below F))ˣ) (M : GL (Fin 2) (New.LocField w)),
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * M =
      M * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c))
    (hZγ_eq : twistedCentralizer w hwσ γ_eff = (Subgroup.centralizer {δ₀}).map
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)))
    (hZγ_comm : ∀ z₁ z₂ : GL (Fin 2) (New.LocField w),
      z₁ ∈ twistedCentralizer w hwσ γ_eff → z₂ ∈ twistedCentralizer w hwσ γ_eff → z₁ * z₂ = z₂ * z₁)
    (M₀ : Subgroup (GL (Fin 2) (New.LocField (w.below F))))
    (hM₀_iff : ∀ g : GL (Fin 2) (New.LocField (w.below F)),
      g ∈ M₀ ↔ g ∈ Subgroup.centralizer {δ₀} ∧ Valued.v (g.det : New.LocField (w.below F)) = 1)
    (hZ_dec : ∀ z ∈ Subgroup.centralizer {δ₀},
      (∃ c : (New.LocField (w.below F))ˣ,
        Valued.v ((Matrix.GeneralLinearGroup.scalar (Fin 2) c * z).det : New.LocField (w.below F)) = 1) ∨
      (Odd d_Δ ∧ ∃ c : (New.LocField (w.below F))ˣ,
        Valued.v ((Matrix.GeneralLinearGroup.scalar (Fin 2) c *
          (Matrix.GeneralLinearGroup.mk'' !![0, Δ; 1, 0]
            (by rw [Matrix.det_fin_two_of]; simp [hΔ_ne]))⁻¹ * z).det :
          New.LocField (w.below F)) = 1))
    (hPi_Z : (Matrix.GeneralLinearGroup.mk'' !![0, Δ; 1, 0]
      (by rw [Matrix.det_fin_two_of]; simp [hΔ_ne]) : GL (Fin 2) (New.LocField (w.below F))) ∈
      Subgroup.centralizer {δ₀})
    (hPiγ_Z : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
      (Matrix.GeneralLinearGroup.mk'' !![0, Δ; 1, 0]
        (by rw [Matrix.det_fin_two_of]; simp [hΔ_ne]) : GL (Fin 2) (New.LocField (w.below F))) ∈
      twistedCentralizer w hwσ γ_eff)
    (hmZ : ∀ m : M₀.map (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)),
      m.1 ∈ twistedCentralizer w hwσ γ_eff)
    (act : ∀ z ∈ twistedCentralizer w hwσ γ_eff, WRepSet w L_max valid → WRepSet w L_max valid)
    (hact_eq : ∀ (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ twistedCentralizer w hwσ γ_eff) a,
      ∃ c : (New.LocField (w.below F))ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) w,
        z * wRep w π Pw L_max valid a =
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
          wRep w π Pw L_max valid (act z hz a) * k₁)
    (huniq : ∀ {a b : WRepSet w L_max valid} {c : (New.LocField (w.below F))ˣ}
      {k₁ : GL (Fin 2) (New.LocField w)}, k₁ ∈ New.localIntGL (Fin 2) w →
      wRep w π Pw L_max valid a =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * wRep w π Pw L_max valid b * k₁ → a = b)
    [MulAction (M₀.map (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)))
      (WRepSet w L_max valid)]
    (hsmul : ∀ (m : M₀.map (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)))
      (a : WRepSet w L_max valid), m • a = act m.1 (hmZ m) a)
    (a b : WRepSet w L_max valid) :
    let v := w.below F
    let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ_eff
    let M_γ := M₀.map ι_loc
    let c_Δ : ℕ := if Even d_Δ then 1 else 2
    let rep := wRep w π Pw L_max valid
    let Pi_δ : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mk'' !![0, Δ; 1, 0]
      (by rw [Matrix.det_fin_two_of]; simp [hΔ_ne])
    let Pi_γ := ι_loc Pi_δ
    let τ_fun := fun x ↦ if Even d_Δ then x else act Pi_γ hPiγ_Z x
    DoubleCoset.mk Z_γ K_w (rep a) = DoubleCoset.mk Z_γ K_w (rep b) ↔
      if c_Δ = 1 then ∃ m : M_γ, m • a = b
      else (∃ m : M_γ, m • a = b) ∨ (∃ m : M_γ, m • τ_fun a = b) := by
  intro v ι_loc K_w Z_γ M_γ c_Δ rep Pi_δ Pi_γ τ_fun
  let Z_δ := Subgroup.centralizer {δ₀}
  have hsc_mul (x y : (New.LocField v)ˣ) :
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x) *
          ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) y) =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (x * y)) := by
    rw [← map_mul, ← map_mul]
  have hsc_inv (x : (New.LocField v)ˣ) :
      (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x))⁻¹ =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x⁻¹) := by
    rw [← map_inv, ← map_inv]
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨z, hzZ, k₁, hk₁, heq⟩
    have heq' : rep b = z * rep a * k₁ := heq
    dsimp only [Z_γ] at hzZ
    rw [hZγ_eq] at hzZ; obtain ⟨z_F, hz_F, rfl⟩ := hzZ
    rcases hZ_dec z_F hz_F with ⟨c, hdet_c⟩ | ⟨ho, c, hdet_c⟩
    · let m₀ : M_γ := ⟨ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c * z_F),
        ⟨_, (hM₀_iff _).mpr ⟨Z_δ.mul_mem (hsc_Z_F c) hz_F, hdet_c⟩, rfl⟩⟩
      obtain ⟨c₁, k₂, hk₂, h1⟩ := hact_eq m₀.1 (hmZ m₀) a
      have hm_ab : m₀ • a = b := by
        rw [hsmul]
        refine (huniq (c := c⁻¹ * c₁) (K_w.mul_mem hk₂ hk₁) ?_).symm
        calc rep b = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
              (m₀.1 * rep a) * k₁ := by
                rw [heq']; dsimp only [m₀]
                rw [map_mul ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) z_F]
                calc ι_loc z_F * rep a * k₁ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
                      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) * ι_loc z_F * rep a * k₁ := by
                        rw [hsc_mul c⁻¹ c, inv_mul_cancel, map_one, map_one, one_mul]
                  _ = _ := by group
          _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
                (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                  rep (act m₀.1 (hmZ m₀) a) * k₂) * k₁ := by rw [h1]
          _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁)) *
                rep (act m₀.1 (hmZ m₀) a) * (k₂ * k₁) := by
                rw [← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹)),
                  ← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹)),
                  hsc_mul c⁻¹ c₁]; group
          _ = _ := rfl
      split_ifs
      · exact ⟨m₀, hm_ab⟩
      · exact Or.inl ⟨m₀, hm_ab⟩
    · have hne : ¬ Even d_Δ := Nat.not_even_iff_odd.mpr ho
      have hc2 : c_Δ ≠ 1 := by simp [c_Δ, hne]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc2]; right
      let m₀ : M_γ := ⟨ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c * Pi_δ⁻¹ * z_F),
        ⟨_, (hM₀_iff _).mpr ⟨Z_δ.mul_mem (Z_δ.mul_mem (hsc_Z_F c) (Z_δ.inv_mem hPi_Z)) hz_F, hdet_c⟩, rfl⟩⟩
      have hτa : τ_fun a = act Pi_γ hPiγ_Z a := by simp [τ_fun, hne]
      obtain ⟨c₁, k₂, hk₂, h1⟩ := hact_eq Pi_γ hPiγ_Z a
      obtain ⟨c₂, k₃, hk₃, h2⟩ := hact_eq m₀.1 (hmZ m₀) (act Pi_γ hPiγ_Z a)
      refine ⟨m₀, ?_⟩
      rw [hsmul, hτa]
      refine (huniq (c := c⁻¹ * c₁ * c₂) (K_w.mul_mem hk₃ (K_w.mul_mem hk₂ hk₁)) ?_).symm
      have hz_pi : Pi_γ⁻¹ * ι_loc z_F * Pi_γ = ι_loc z_F := by
        calc Pi_γ⁻¹ * ι_loc z_F * Pi_γ = Pi_γ⁻¹ * (ι_loc z_F * Pi_γ) := by group
          _ = Pi_γ⁻¹ * (Pi_γ * ι_loc z_F) := by
                rw [hZγ_comm _ Pi_γ (hZγ_eq ▸ ⟨z_F, hz_F, rfl⟩) hPiγ_Z]
          _ = ι_loc z_F := by group
      calc rep b = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
            (m₀.1 * (Pi_γ * rep a)) * k₁ := by
              rw [heq']; dsimp only [m₀]
              rw [map_mul ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c * Pi_δ⁻¹) z_F,
                map_mul ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) Pi_δ⁻¹,
                map_inv ι_loc Pi_δ]
              calc ι_loc z_F * rep a * k₁
                  = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
                      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) *
                      (Pi_γ⁻¹ * ι_loc z_F * Pi_γ) * rep a * k₁ := by
                        rw [hsc_mul c⁻¹ c, inv_mul_cancel, map_one, map_one, one_mul, hz_pi]
                _ = _ := by dsimp only [Pi_γ]; group
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
              (m₀.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                rep (act Pi_γ hPiγ_Z a) * k₂)) * k₁ := by rw [h1]
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁)) *
              (m₀.1 * rep (act Pi_γ hPiγ_Z a)) * (k₂ * k₁) := by
              calc ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
                    (m₀.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                      rep (act Pi_γ hPiγ_Z a) * k₂)) * k₁
                  = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
                      ((m₀.1 * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)) *
                        rep (act Pi_γ hPiγ_Z a) * k₂) * k₁ := by group
                _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
                      ((ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) * m₀.1) *
                        rep (act Pi_γ hPiγ_Z a) * k₂) * k₁ := by rw [hιsc_comm c₁ m₀.1]
                _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
                      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)) *
                      (m₀.1 * rep (act Pi_γ hPiγ_Z a)) * (k₂ * k₁) := by dsimp only [ι_loc]; group
                _ = _ := by rw [hsc_mul]
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁ * c₂)) *
              rep (act m₀.1 (hmZ m₀) (act Pi_γ hPiγ_Z a)) * (k₃ * (k₂ * k₁)) := by
              rw [h2]
              calc ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁)) *
                    (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                      rep (act m₀.1 (hmZ m₀) (act Pi_γ hPiγ_Z a)) * k₃) * (k₂ * k₁)
                  = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁)) *
                      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂)) *
                      rep (act m₀.1 (hmZ m₀) (act Pi_γ hPiγ_Z a)) * (k₃ * (k₂ * k₁)) := by group
                _ = _ := by rw [hsc_mul]
        _ = _ := rfl
  · intro h
    have hcases : (∃ m : M_γ, m • a = b) ∨ (¬ Even d_Δ ∧ ∃ m : M_γ, m • τ_fun a = b) := by
      rcases Nat.even_or_odd d_Δ with he | ho
      · have hc1 : c_Δ = 1 := ite_eq_left_iff.mpr fun h0 ↦ absurd he h0
        rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hc1 h0] at h
        exact Or.inl h
      · have hne : ¬ Even d_Δ := Nat.not_even_iff_odd.mpr ho
        have hc2 : c_Δ ≠ 1 := by simp [c_Δ, hne]
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc2] at h
        rcases h with hm | hm
        · exact Or.inl hm
        · exact Or.inr ⟨hne, hm⟩
    rcases hcases with ⟨m, rfl⟩ | ⟨hne, m, rfl⟩
    · rw [hsmul]
      obtain ⟨c, k₁, hk₁, heq⟩ := hact_eq m.1 (hmZ m) a
      refine ⟨ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) * m.1,
        Z_γ.mul_mem (hsc_Z c⁻¹) (hmZ m), k₁⁻¹, K_w.inv_mem hk₁, ?_⟩
      change rep (act m.1 (hmZ m) a) = _
      rw [mul_assoc _ m.1 (rep a), heq]
      calc rep (act m.1 (hmZ m) a)
          = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c))⁻¹ *
              (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
                rep (act m.1 (hmZ m) a) * k₁) * k₁⁻¹ := by group
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹) *
              (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
                rep (act m.1 (hmZ m) a) * k₁) * k₁⁻¹ := by rw [hsc_inv]
    · have hτa : τ_fun a = act Pi_γ hPiγ_Z a := by simp [τ_fun, hne]
      rw [hsmul, hτa]
      obtain ⟨c₁, k₁, hk₁, h1⟩ := hact_eq Pi_γ hPiγ_Z a
      obtain ⟨c₂, k₂, hk₂, h2⟩ := hact_eq m.1 (hmZ m) (act Pi_γ hPiγ_Z a)
      refine ⟨ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)⁻¹) * (m.1 * Pi_γ),
        Z_γ.mul_mem (hsc_Z _) (Z_γ.mul_mem (hmZ m) hPiγ_Z), (k₂ * k₁)⁻¹,
        K_w.inv_mem (K_w.mul_mem hk₂ hk₁), ?_⟩
      have hmul : m.1 * Pi_γ * rep a =
          ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
            rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) * (k₂ * k₁) := by
        calc m.1 * Pi_γ * rep a = m.1 * (Pi_γ * rep a) := by group
          _ = m.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                rep (act Pi_γ hPiγ_Z a) * k₁) := by rw [h1]
          _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                (m.1 * rep (act Pi_γ hPiγ_Z a)) * k₁ := by
                calc m.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                      rep (act Pi_γ hPiγ_Z a) * k₁)
                    = (m.1 * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)) *
                        rep (act Pi_γ hPiγ_Z a) * k₁ := by group
                  _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) * m.1) *
                        rep (act Pi_γ hPiγ_Z a) * k₁ := by rw [hιsc_comm c₁ m.1]
                  _ = _ := by dsimp only [ι_loc]; group
          _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                  rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) * k₂) * k₁ := by rw [h2]
          _ = _ := by
                rw [← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)),
                  ← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)),
                  hsc_mul c₁ c₂]; group
      change rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) = _
      rw [mul_assoc _ (m.1 * Pi_γ) (rep a), hmul]
      calc rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a))
          = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)))⁻¹ *
              (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
                rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) * (k₂ * k₁)) * (k₂ * k₁)⁻¹ := by group
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)⁻¹) *
              (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
                rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) * (k₂ * k₁)) * (k₂ * k₁)⁻¹ := by rw [hsc_inv]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
