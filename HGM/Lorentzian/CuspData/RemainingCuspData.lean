import HGM.Core.Hyperbolic.HoroballCusp
import HGM.Lorentzian.Vertical.OrbitBridge

/-! Finite horoball certificates for the 25 remaining Cartan-path lattices.
Generated from exact arithmetic; all obligations are pure kernel decisions.
All 25 certificates and their exact Gram-matrix bridges have been checked by Lean. -/

namespace HGM.Lorentzian.RemainingCuspData

open HGM.Core.HoroballCusp

/-- Rank 7 cusp certificate, 12 roots and 26 exact DFS nodes. -/
def cert_A1_1_1_10_B2_6_12 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 13, 19, 23, 24], ![4, 2, 4, 8, 13, 19, 23], ![8, 4, 2, 4, 8, 13, 19], ![13, 8, 4, 2, 4, 8, 13], ![19, 13, 8, 4, 2, 4, 8], ![23, 19, 13, 8, 4, 2, 4], ![24, 23, 19, 13, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -6, 1, 2, -2, -4, 8], ![-1, 5, 0, -3, 1, 4, -7], ![0, 3, -2, 1, 1, 0, 0], ![0, -1, 2, -1, 1, 1, 0], ![0, -2, -2, 3, -1, -1, 0], ![0, -2, 2, -2, -1, -2, 0], ![1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 1], ![-112, -128, -118, -93, -73, -42, -16], ![-203, -232, -214, -168, -132, -76, -29], ![-168, -192, -177, -139, -109, -63, -24], ![98, 112, 104, 82, 64, 37, 14], ![28, 32, 29, 23, 18, 10, 4], ![22, 25, 23, 18, 14, 8, 3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1], ![-1, 2, 0, 1, 0], ![-1, 0, 2, 0, 1], ![-1, 1, 0, 4, 1], ![-1, 0, 1, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 156
  M_pos := by decide +kernel
  c := ![78, 26, 13, 3, 480]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1], ![0, 3, -1, 1, -1], ![0, 0, 4, -1, 1], ![0, 0, 0, 13, 3], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, -1, 1, 4, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 13, 3]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_10_B2_6_12. -/
theorem nonreflective_A1_1_1_10_B2_6_12 :
    (reflSubgroup cert_A1_1_1_10_B2_6_12.G_symm).index = 0 :=
  cert_A1_1_1_10_B2_6_12.horoball_nonreflective

/-- Rank 7 cusp certificate, 20 roots and 46 exact DFS nodes. -/
def cert_A1_1_1_8_B2_18 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 7, 5, 5, 7], ![4, 2, 4, 7, 7, 5, 5], ![7, 4, 2, 4, 7, 7, 5], ![7, 7, 4, 2, 4, 7, 7], ![5, 7, 7, 4, 2, 4, 7], ![5, 5, 7, 7, 4, 2, 4], ![7, 5, 5, 7, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 1, -1, 1, 0, -1, -4], ![0, -1, 1, -3, 0, 0, 3], ![1, 1, 0, 2, -2, 3, 0], ![0, -1, 0, -1, 2, -4, 0], ![-1, 0, 0, 0, -1, 4, 0], ![-1, 0, -1, 3, 4, -3, 0], ![-1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, -1], ![9, 12, 14, 10, 4, 3, 7], ![48, 64, 83, 67, 28, 15, 40], ![3, 4, 6, 5, 2, 1, 3], ![12, 16, 20, 16, 7, 4, 9], ![3, 4, 5, 4, 2, 1, 2], ![-10, -13, -17, -14, -6, -3, -8]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1], ![-1, 2, 1, 0, 1], ![-1, 1, 2, 0, 1], ![-1, 0, 0, 2, 0], ![-1, 1, 1, 0, 4]]
  G_red_eq_int := by decide +kernel
  M := 60
  M_pos := by decide +kernel
  c := ![30, 10, 5, 3, 192]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1], ![0, 3, 1, -1, 1], ![0, 0, 4, -1, 1], ![0, 0, 0, 5, -1], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, -1, -1, 1, 5]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_8_B2_18. -/
theorem nonreflective_A1_1_1_8_B2_18 :
    (reflSubgroup cert_A1_1_1_8_B2_18.G_symm).index = 0 :=
  cert_A1_1_1_8_B2_18.horoball_nonreflective

/-- Rank 7 cusp certificate, 20 roots and 46 exact DFS nodes. -/
def cert_A1_1_1_8_B2_6_12 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 4, 5, 7, 8, 8], ![3, 2, 3, 4, 5, 7, 8], ![4, 3, 2, 3, 4, 5, 7], ![5, 4, 3, 2, 3, 4, 5], ![7, 5, 4, 3, 2, 3, 4], ![8, 7, 5, 4, 3, 2, 3], ![8, 8, 7, 5, 4, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 0, 0, 1, -1, 3], ![-1, 0, 0, 0, -1, 3, -4], ![0, -1, 0, 0, 0, -3, 0], ![0, 1, 1, -1, -1, 0, 0], ![0, 1, -2, 1, 2, 1, 0], ![0, 0, 0, 1, -1, 2, 0], ![-1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, -1], ![12, 9, 8, 6, 3, 3, 3], ![44, 33, 28, 19, 9, 10, 11], ![32, 24, 21, 14, 7, 8, 8], ![24, 18, 15, 10, 5, 5, 6], ![-4, -3, -3, -2, -1, -1, -1], ![-9, -7, -6, -4, -2, -2, -2]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, 0], ![0, 2, -1, -1, -1], ![-1, -1, 2, 0, 0], ![0, -1, 0, 2, 1], ![0, -1, 0, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 20
  M_pos := by decide +kernel
  c := ![10, 10, 5, 1, 64]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, 0], ![0, 2, -1, -1, -1], ![0, 0, 2, -1, -1], ![0, 0, 0, 5, 1], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![1, 3, 2, -1, 5]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_8_B2_6_12. -/
theorem nonreflective_A1_1_1_8_B2_6_12 :
    (reflSubgroup cert_A1_1_1_8_B2_6_12.G_symm).index = 0 :=
  cert_A1_1_1_8_B2_6_12.horoball_nonreflective

/-- Rank 7 cusp certificate, 8 roots and 20 exact DFS nodes. -/
def cert_A1_1_1_5_B2_9 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 4, 5, 7, 9, 11], ![3, 2, 3, 4, 5, 7, 9], ![4, 3, 2, 3, 4, 5, 7], ![5, 4, 3, 2, 3, 4, 5], ![7, 5, 4, 3, 2, 3, 4], ![9, 7, 5, 4, 3, 2, 3], ![11, 9, 7, 5, 4, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, 0, 0, -1, -1, 4], ![1, 1, 0, 0, 1, 2, -5], ![-1, -1, 1, 0, 0, -1, 0], ![0, 0, -1, 0, 2, -1, 0], ![0, -1, 0, 1, -2, 1, 0], ![-1, 0, -1, -2, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, -1], ![30, 24, 15, 11, 8, 4, 5], ![-20, -16, -10, -8, -6, -3, -3], ![10, 8, 5, 4, 3, 1, 2], ![-35, -28, -18, -13, -10, -5, -5], ![-50, -40, -26, -19, -14, -7, -7], ![-21, -17, -11, -8, -6, -3, -3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, 0], ![0, 2, 0, 0, -1], ![-1, 0, 2, 0, 0], ![0, 0, 0, 6, -3], ![0, -1, 0, -3, 8]]
  G_red_eq_int := by decide +kernel
  M := 2
  M_pos := by decide +kernel
  c := ![1, 1, 3, 3, 12]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, 0], ![0, 2, 0, 0, -1], ![0, 0, 1, 0, 0], ![0, 0, 0, 2, -1], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 0, 0, 1, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 6, -3]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_5_B2_9. -/
theorem nonreflective_A1_1_1_5_B2_9 :
    (reflSubgroup cert_A1_1_1_5_B2_9.G_symm).index = 0 :=
  cert_A1_1_1_5_B2_9.horoball_nonreflective

/-- Rank 7 cusp certificate, 20 roots and 46 exact DFS nodes. -/
def cert_A1_1_1_3_4_B2_18 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 5, 7, 8, 8, 7], ![3, 2, 3, 5, 7, 8, 8], ![5, 3, 2, 3, 5, 7, 8], ![7, 5, 3, 2, 3, 5, 7], ![8, 7, 5, 3, 2, 3, 5], ![8, 8, 7, 5, 3, 2, 3], ![7, 8, 8, 7, 5, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 1, -1, 0, -1, -1, 0], ![1, -1, 2, 0, 2, 3, 3], ![-1, 0, -1, -1, -2, -3, -4], ![0, 0, 0, 2, 1, 0, 0], ![0, 0, 0, -1, 0, 3, 0], ![0, 0, -1, 0, 0, -3, 0], ![-1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, -1], ![33, 32, 24, 17, 10, 7, 8], ![12, 12, 9, 6, 3, 2, 3], ![-12, -12, -9, -6, -4, -3, -3], ![24, 24, 18, 13, 8, 6, 6], ![-4, -4, -3, -2, -1, -1, -1], ![-9, -9, -7, -5, -3, -2, -2]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1], ![-1, 2, 0, 0, 0], ![-1, 0, 2, 1, 1], ![-1, 0, 1, 2, 1], ![-1, 0, 1, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 60
  M_pos := by decide +kernel
  c := ![30, 10, 5, 3, 192]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1], ![0, 3, -1, -1, -1], ![0, 0, 4, 1, 1], ![0, 0, 0, 5, 1], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 1, -1, -1, 5]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_3_4_B2_18. -/
theorem nonreflective_A1_1_1_3_4_B2_18 :
    (reflSubgroup cert_A1_1_1_3_4_B2_18.G_symm).index = 0 :=
  cert_A1_1_1_3_4_B2_18.horoball_nonreflective

/-- Rank 7 cusp certificate, 14 roots and 40 exact DFS nodes. -/
def cert_A1_18_B2_7 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 4, 5, 7, 8, 9], ![3, 2, 3, 4, 5, 7, 8], ![4, 3, 2, 3, 4, 5, 7], ![5, 4, 3, 2, 3, 4, 5], ![7, 5, 4, 3, 2, 3, 4], ![8, 7, 5, 4, 3, 2, 3], ![9, 8, 7, 5, 4, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, -1, 0, 1, -1, 0, 0], ![0, 1, 0, -2, 2, 2, -3], ![1, 0, 1, 1, -1, -2, 4], ![-1, 0, -1, -1, 1, -1, 0], ![-1, 0, 0, 2, -3, -1, 0], ![1, 0, 0, -1, 3, 3, 0], ![1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 1], ![-5, -4, -3, -3, -2, -1, -1], ![-8, -8, -6, -7, -6, -3, -4], ![-24, -24, -18, -18, -15, -7, -8], ![-20, -20, -15, -15, -13, -6, -7], ![12, 12, 9, 9, 8, 4, 4], ![9, 9, 7, 7, 6, 3, 3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, 0, 0], ![0, 2, 0, -1, -1], ![0, 0, 2, -1, 0], ![0, -1, -1, 2, 0], ![0, -1, 0, 0, 6]]
  G_red_eq_int := by decide +kernel
  M := 4
  M_pos := by decide +kernel
  c := ![8, 2, 2, 1, 21]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![1, 0, 0, 0, 0], ![0, 2, 0, -1, -1], ![0, 0, 2, -1, 0], ![0, 0, 0, 2, -1], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 3, 1, 2, 4]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 21]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_18_B2_7. -/
theorem nonreflective_A1_18_B2_7 :
    (reflSubgroup cert_A1_18_B2_7.G_symm).index = 0 :=
  cert_A1_18_B2_7.horoball_nonreflective

/-- Rank 7 cusp certificate, 4 roots and 12 exact DFS nodes. -/
def cert_A1_18_B2_3_5 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 8, 7, 5], ![4, 2, 4, 7, 8, 8, 7], ![7, 4, 2, 4, 7, 8, 8], ![8, 7, 4, 2, 4, 7, 8], ![8, 8, 7, 4, 2, 4, 7], ![7, 8, 8, 7, 4, 2, 4], ![5, 7, 8, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 1, 1, -2, -1, -2, -1], ![0, -1, -3, 4, 2, 6, 1], ![0, 1, 4, -4, -3, -9, 0], ![1, -1, -7, 5, 5, 13, 0], ![-1, 1, 7, -5, -4, -12, 0], ![0, -1, -4, 3, 2, 7, 0], ![1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 1], ![2, 2, 1, 1, 1, 0, 0], ![1, 1, 0, 1, 2, 1, 1], ![-3, -3, -3, -4, -6, -5, -2], ![-3, -3, -2, -2, -4, -4, -2], ![3, 3, 2, 3, 5, 4, 2], ![5, 6, 5, 6, 9, 7, 3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, 0], ![0, 2, -1, -1, -1], ![-1, -1, 4, -1, -1], ![0, -1, -1, 4, 1], ![0, -1, -1, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 44
  M_pos := by decide +kernel
  c := ![22, 22, 33, 1, 120]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, 0], ![0, 2, -1, -1, -1], ![0, 0, 2, -1, -1], ![0, 0, 0, 11, -1], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![1, 1, 2, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 6, -3, -3]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_18_B2_3_5. -/
theorem nonreflective_A1_18_B2_3_5 :
    (reflSubgroup cert_A1_18_B2_3_5.G_symm).index = 0 :=
  cert_A1_18_B2_3_5.horoball_nonreflective

/-- Rank 7 cusp certificate, 14 roots and 40 exact DFS nodes. -/
def cert_A1_14_B2_3_12 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 9, 15, 20, 23, 24], ![4, 2, 4, 9, 15, 20, 23], ![9, 4, 2, 4, 9, 15, 20], ![15, 9, 4, 2, 4, 9, 15], ![20, 15, 9, 4, 2, 4, 9], ![23, 20, 15, 9, 4, 2, 4], ![24, 23, 20, 15, 9, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 1, 1, -1, -4, 8], ![-1, 0, -1, -1, 0, 8, -7], ![0, 0, -1, -1, 2, -7, 0], ![0, 1, 3, 2, -2, 2, 0], ![0, -2, -4, -1, 2, 4, 0], ![0, 1, 3, 0, -2, -5, 0], ![1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 1], ![-98, -112, -113, -96, -65, -33, -14], ![168, 192, 193, 163, 109, 55, 24], ![-98, -112, -112, -94, -63, -32, -14], ![133, 152, 153, 129, 86, 43, 19], ![28, 32, 32, 27, 18, 9, 4], ![22, 25, 25, 21, 14, 7, 3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, 0, 0], ![0, 2, 0, -1, -1], ![0, 0, 2, -1, 0], ![0, -1, -1, 2, 0], ![0, -1, 0, 0, 6]]
  G_red_eq_int := by decide +kernel
  M := 4
  M_pos := by decide +kernel
  c := ![8, 2, 2, 1, 21]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![1, 0, 0, 0, 0], ![0, 2, 0, -1, -1], ![0, 0, 2, -1, 0], ![0, 0, 0, 2, -1], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 3, 1, 2, 4]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 21]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_14_B2_3_12. -/
theorem nonreflective_A1_14_B2_3_12 :
    (reflSubgroup cert_A1_14_B2_3_12.G_symm).index = 0 :=
  cert_A1_14_B2_3_12.horoball_nonreflective

/-- Rank 7 cusp certificate, 8 roots and 20 exact DFS nodes. -/
def cert_A1_14_B2_3_5 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 5, 12, 19, 23, 23, 20], ![5, 2, 5, 12, 19, 23, 23], ![12, 5, 2, 5, 12, 19, 23], ![19, 12, 5, 2, 5, 12, 19], ![23, 19, 12, 5, 2, 5, 12], ![23, 23, 19, 12, 5, 2, 5], ![20, 23, 23, 19, 12, 5, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, -1, -1, -1, -1, -1], ![0, 0, 3, 2, 2, 6, 1], ![1, -1, -5, -2, 0, -13, 0], ![-1, 2, 5, 2, -3, 14, 0], ![-1, -1, -3, -2, 3, -8, 0], ![0, 1, 3, 0, -2, 4, 0], ![-1, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, -1], ![68, 68, 54, 31, 11, 4, 12], ![8, 8, 6, 3, 1, 1, 2], ![37, 37, 29, 16, 5, 2, 8], ![18, 18, 14, 8, 3, 1, 3], ![-14, -14, -11, -6, -2, -1, -3], ![-50, -49, -38, -21, -7, -3, -10]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, 0, -1, -1], ![-1, 2, 0, 1, 1], ![0, 0, 2, 0, 0], ![-1, 1, 0, 4, -1], ![-1, 1, 0, -1, 12]]
  G_red_eq_int := by decide +kernel
  M := 6
  M_pos := by decide +kernel
  c := ![3, 1, 12, 5, 63]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, 0, -1, -1], ![0, 3, 0, 1, 1], ![0, 0, 1, 0, 0], ![0, 0, 0, 2, -1], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![1, -1, 0, 3, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 10, -5]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_14_B2_3_5. -/
theorem nonreflective_A1_14_B2_3_5 :
    (reflSubgroup cert_A1_14_B2_3_5.G_symm).index = 0 :=
  cert_A1_14_B2_3_5.horoball_nonreflective

/-- Rank 9 cusp certificate, 32 roots and 92 exact DFS nodes. -/
def cert_A1_1_1_18_B2_30 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 5, 12, 20, 28, 35, 39, 40, 40], ![5, 2, 5, 12, 20, 28, 35, 39, 40], ![12, 5, 2, 5, 12, 20, 28, 35, 39], ![20, 12, 5, 2, 5, 12, 20, 28, 35], ![28, 20, 12, 5, 2, 5, 12, 20, 28], ![35, 28, 20, 12, 5, 2, 5, 12, 20], ![39, 35, 28, 20, 12, 5, 2, 5, 12], ![40, 39, 35, 28, 20, 12, 5, 2, 5], ![40, 40, 39, 35, 28, 20, 12, 5, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, -1, 0, 5, -1, -3, 1, -27], ![1, -1, 3, 2, -19, 4, 13, -4, 32], ![0, 1, -3, -4, 20, 0, -12, 0, 0], ![-1, 0, 2, 4, -11, -7, 4, 7, 0], ![-1, 0, -1, -4, 8, 8, -4, -8, 0], ![0, 2, -2, 2, 8, -13, -8, 12, 0], ![0, -3, 3, 0, -15, 12, 13, -11, 0], ![0, 2, -2, -1, 12, -7, -11, 7, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![-896, -756, -551, -324, -163, -100, -100, -152, -269], ![128, 108, 80, 48, 23, 12, 12, 20, 37], ![-3616, -3051, -2223, -1307, -654, -394, -394, -611, -1090], ![-352, -297, -216, -127, -64, -39, -39, -60, -106], ![-1984, -1674, -1220, -718, -360, -217, -216, -334, -596], ![512, 432, 315, 185, 92, 55, 55, 86, 155], ![-800, -675, -492, -290, -146, -88, -87, -134, -239], ![-83, -70, -51, -30, -15, -9, -9, -14, -25]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, -1, 0, -1], ![0, 2, -1, -1, 0, 0, -1], ![-1, -1, 2, 0, 0, 0, 1], ![0, -1, 0, 2, 0, 0, 0], ![-1, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2, -1], ![-1, -1, 1, 0, 0, -1, 4]]
  G_red_eq_int := by decide +kernel
  M := 20
  M_pos := by decide +kernel
  c := ![10, 10, 5, 1, 6, 10, 40]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, -1, 0, -1], ![0, 2, -1, -1, 0, 0, -1], ![0, 0, 2, -1, -1, 0, 0], ![0, 0, 0, 5, -1, 0, -2], ![0, 0, 0, 0, 2, 0, -1], ![0, 0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 2, 1, 1, 1, 1, 2]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 4]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_18_B2_30. -/
theorem nonreflective_A1_1_1_18_B2_30 :
    (reflSubgroup cert_A1_1_1_18_B2_30.G_symm).index = 0 :=
  cert_A1_1_1_18_B2_30.horoball_nonreflective

/-- Rank 9 cusp certificate, 32 roots and 92 exact DFS nodes. -/
def cert_A1_1_1_18_B2_24 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 9, 13, 19, 24, 29, 35], ![4, 2, 4, 7, 9, 13, 19, 24, 29], ![7, 4, 2, 4, 7, 9, 13, 19, 24], ![9, 7, 4, 2, 4, 7, 9, 13, 19], ![13, 9, 7, 4, 2, 4, 7, 9, 13], ![19, 13, 9, 7, 4, 2, 4, 7, 9], ![24, 19, 13, 9, 7, 4, 2, 4, 7], ![29, 24, 19, 13, 9, 7, 4, 2, 4], ![35, 29, 24, 19, 13, 9, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, -1, 2, 1, -1, -4, 2, 4, -12], ![0, 2, -4, -2, 2, 7, -5, -8, 12], ![0, -2, 4, 2, -1, -5, 6, 9, 0], ![0, 2, -4, -2, 0, 3, -5, -11, 5], ![1, 0, -1, -1, 2, 8, 0, 5, 0], ![-1, -1, 4, 3, -4, -14, 3, 0, 0], ![-1, 0, 0, -1, 2, 5, -1, 3, 0], ![0, -2, 4, 3, -2, -9, 4, 3, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![1233, 988, 741, 588, 418, 210, 114, 113, 94], ![928, 743, 558, 444, 315, 158, 87, 86, 70], ![429, 344, 257, 204, 146, 73, 39, 40, 34], ![-73, -58, -44, -36, -26, -13, -7, -7, -6], ![376, 301, 226, 180, 128, 64, 35, 35, 29], ![402, 322, 242, 192, 136, 68, 37, 37, 31], ![-301, -241, -181, -144, -102, -51, -28, -28, -23], ![-65, -52, -39, -31, -22, -11, -6, -6, -5]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1, 0, -1], ![-1, 2, 1, 0, 0, 0, 1], ![-1, 1, 2, 0, 0, 0, 0], ![-1, 0, 0, 2, 1, 0, 1], ![-1, 0, 0, 1, 2, 0, 0], ![0, 0, 0, 0, 0, 2, -1], ![-1, 1, 0, 1, 0, -1, 4]]
  G_red_eq_int := by decide +kernel
  M := 60
  M_pos := by decide +kernel
  c := ![30, 10, 5, 3, 18, 30, 120]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1, 0, -1], ![0, 3, 1, -1, -1, 0, 1], ![0, 0, 4, -1, -1, 0, -2], ![0, 0, 0, 5, 1, 0, 2], ![0, 0, 0, 0, 2, 0, -1], ![0, 0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![1, -1, 1, -1, 1, 1, 2]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 4]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_18_B2_24. -/
theorem nonreflective_A1_1_1_18_B2_24 :
    (reflSubgroup cert_A1_1_1_18_B2_24.G_symm).index = 0 :=
  cert_A1_1_1_18_B2_24.horoball_nonreflective

/-- Rank 9 cusp certificate, 32 roots and 92 exact DFS nodes. -/
def cert_A1_1_1_18_B2_20 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 13, 19, 24, 29, 35, 40], ![4, 2, 4, 8, 13, 19, 24, 29, 35], ![8, 4, 2, 4, 8, 13, 19, 24, 29], ![13, 8, 4, 2, 4, 8, 13, 19, 24], ![19, 13, 8, 4, 2, 4, 8, 13, 19], ![24, 19, 13, 8, 4, 2, 4, 8, 13], ![29, 24, 19, 13, 8, 4, 2, 4, 8], ![35, 29, 24, 19, 13, 8, 4, 2, 4], ![40, 35, 29, 24, 19, 13, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 1, 0, -1, -1, -1, -2, -2, 8], ![0, -3, 2, -4, -3, -1, 19, 3, -11], ![-1, 2, -2, 3, 2, 0, -18, -5, 0], ![-1, 0, -1, 8, 7, 6, -7, 9, 0], ![0, 2, -1, -3, -2, -3, -5, -6, 0], ![0, -2, 1, 1, 0, 2, 11, 6, 0], ![0, 0, 1, -4, -3, -4, 0, -7, 0], ![0, 1, -2, 7, 6, 5, -12, 5, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![660, 480, 301, 190, 135, 113, 124, 135, 169], ![605, 440, 276, 174, 122, 102, 113, 123, 155], ![231, 168, 106, 67, 48, 41, 44, 47, 58], ![-220, -160, -101, -63, -44, -37, -40, -44, -56], ![374, 272, 170, 106, 75, 63, 70, 78, 98], ![66, 48, 30, 19, 14, 12, 13, 14, 17], ![-165, -120, -75, -47, -34, -29, -32, -35, -43], ![-59, -43, -27, -17, -12, -10, -11, -12, -15]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1, -1, 0], ![-1, 2, 1, 1, 1, 1, 0], ![-1, 1, 2, 1, 1, 0, 0], ![-1, 1, 1, 2, 1, 1, 0], ![-1, 1, 1, 1, 2, 0, 0], ![-1, 1, 0, 1, 0, 4, 1], ![0, 0, 0, 0, 0, 1, 2]]
  G_red_eq_int := by decide +kernel
  M := 60
  M_pos := by decide +kernel
  c := ![30, 10, 5, 3, 18, 6, 96]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1, -1, 0], ![0, 3, 1, 1, 1, 1, 0], ![0, 0, 4, 1, 1, -2, 0], ![0, 0, 0, 5, 1, 2, 0], ![0, 0, 0, 0, 2, -1, 0], ![0, 0, 0, 0, 0, 5, 2], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![-1, 1, -1, 1, -1, -2, 1]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, -4, 0]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_18_B2_20. -/
theorem nonreflective_A1_1_1_18_B2_20 :
    (reflSubgroup cert_A1_1_1_18_B2_20.G_symm).index = 0 :=
  cert_A1_1_1_18_B2_20.horoball_nonreflective

/-- Rank 9 cusp certificate, 42 roots and 120 exact DFS nodes. -/
def cert_A1_1_1_4_12_B2_30 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 5, 12, 19, 23, 23, 20, 17, 17], ![5, 2, 5, 12, 19, 23, 23, 20, 17], ![12, 5, 2, 5, 12, 19, 23, 23, 20], ![19, 12, 5, 2, 5, 12, 19, 23, 23], ![23, 19, 12, 5, 2, 5, 12, 19, 23], ![23, 23, 19, 12, 5, 2, 5, 12, 19], ![20, 23, 23, 19, 12, 5, 2, 5, 12], ![17, 20, 23, 23, 19, 12, 5, 2, 5], ![17, 17, 20, 23, 23, 19, 12, 5, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 1, 0, 0, 0, 0, -3, -1, 19], ![0, -2, 0, 0, -1, 0, 9, 3, -16], ![0, 2, 0, -1, 2, -1, -12, -3, 0], ![0, -1, 0, 2, -1, 3, 9, 0, 0], ![1, 0, -1, -2, -2, -6, -1, 3, 0], ![-1, 0, 2, 2, 4, 7, -5, -3, 0], ![-1, 0, -1, -2, -3, -4, 5, 1, 0], ![0, 0, 1, 0, 2, 4, -6, -1, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![1328, 1577, 1790, 1753, 1359, 751, 250, 107, 358], ![624, 741, 842, 826, 642, 356, 119, 50, 167], ![64, 76, 87, 86, 67, 37, 12, 5, 18], ![-192, -228, -260, -256, -199, -110, -37, -16, -52], ![144, 171, 194, 190, 147, 81, 27, 12, 39], ![64, 76, 86, 84, 65, 36, 12, 5, 17], ![432, 513, 582, 570, 442, 244, 81, 35, 117], ![-37, -44, -50, -49, -38, -21, -7, -3, -10]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1, -1, -1], ![-1, 2, 0, 0, 1, 1, 0], ![-1, 0, 2, 1, 0, 0, 0], ![-1, 0, 1, 2, 0, 0, 0], ![-1, 1, 0, 0, 2, 1, 0], ![-1, 1, 0, 0, 1, 2, 1], ![-1, 0, 0, 0, 0, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 420
  M_pos := by decide +kernel
  c := ![210, 70, 35, 21, 14, 10, 960]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1, -1, -1], ![0, 3, -1, -1, 1, 1, -1], ![0, 0, 4, 1, -1, -1, -2], ![0, 0, 0, 5, -1, -1, -2], ![0, 0, 0, 0, 6, 1, -3], ![0, 0, 0, 0, 0, 7, 3], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![9, 4, 3, 3, 4, -3, 7]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_4_12_B2_30. -/
theorem nonreflective_A1_1_1_4_12_B2_30 :
    (reflSubgroup cert_A1_1_1_4_12_B2_30.G_symm).index = 0 :=
  cert_A1_1_1_4_12_B2_30.horoball_nonreflective

/-- Rank 9 cusp certificate, 42 roots and 120 exact DFS nodes. -/
def cert_A1_1_1_4_12_B2_15 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 4, 5, 7, 9, 12, 15, 17], ![3, 2, 3, 4, 5, 7, 9, 12, 15], ![4, 3, 2, 3, 4, 5, 7, 9, 12], ![5, 4, 3, 2, 3, 4, 5, 7, 9], ![7, 5, 4, 3, 2, 3, 4, 5, 7], ![9, 7, 5, 4, 3, 2, 3, 4, 5], ![12, 9, 7, 5, 4, 3, 2, 3, 4], ![15, 12, 9, 7, 5, 4, 3, 2, 3], ![17, 15, 12, 9, 7, 5, 4, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, -1, 0, 0, 0, 1, 0, -4, 40], ![0, 2, 0, -1, 0, -2, 0, 3, -48], ![0, -1, 0, 1, 0, 2, 0, 2, 0], ![1, 1, 1, 0, 0, -2, 0, 5, -1], ![-1, -1, -1, 1, -1, 1, 0, -4, 0], ![0, 0, 0, -1, 1, -1, 0, 0, 0], ![0, -1, -1, 1, 0, 2, 1, -2, 0], ![-1, 0, 0, -1, 1, -1, -2, -7, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![-672, -553, -435, -336, -218, -159, -118, -59, -59], ![1440, 1185, 931, 720, 465, 338, 254, 127, 128], ![-130, -107, -84, -64, -42, -31, -22, -11, -11], ![-209, -172, -135, -104, -68, -49, -36, -18, -18], ![-79, -65, -51, -40, -26, -19, -14, -7, -7], ![672, 553, 434, 336, 217, 158, 119, 59, 60], ![-192, -158, -124, -96, -62, -45, -34, -17, -17], ![-34, -28, -22, -17, -11, -8, -6, -3, -3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, -1, 0, -1], ![0, 2, -1, 0, 0, -1, -1], ![-1, -1, 2, 0, 0, 0, 1], ![-1, 0, 0, 2, 1, 0, 1], ![-1, 0, 0, 1, 2, 0, 0], ![0, -1, 0, 0, 0, 2, 1], ![-1, -1, 1, 1, 0, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 420
  M_pos := by decide +kernel
  c := ![210, 210, 105, 21, 14, 10, 960]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, -1, 0, -1], ![0, 2, -1, 0, 0, -1, -1], ![0, 0, 2, -1, -1, -1, 0], ![0, 0, 0, 5, 1, -1, 2], ![0, 0, 0, 0, 6, -1, -3], ![0, 0, 0, 0, 0, 7, 3], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 1, -2, -4, 3, -3, 7]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_4_12_B2_15. -/
theorem nonreflective_A1_1_1_4_12_B2_15 :
    (reflSubgroup cert_A1_1_1_4_12_B2_15.G_symm).index = 0 :=
  cert_A1_1_1_4_12_B2_15.horoball_nonreflective

/-- Rank 9 cusp certificate, 30 roots and 78 exact DFS nodes. -/
def cert_A1_1_1_4_10_B2_24 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 5, 13, 25, 41, 60, 80, 100, 119], ![5, 2, 5, 13, 25, 41, 60, 80, 100], ![13, 5, 2, 5, 13, 25, 41, 60, 80], ![25, 13, 5, 2, 5, 13, 25, 41, 60], ![41, 25, 13, 5, 2, 5, 13, 25, 41], ![60, 41, 25, 13, 5, 2, 5, 13, 25], ![80, 60, 41, 25, 13, 5, 2, 5, 13], ![100, 80, 60, 41, 25, 13, 5, 2, 5], ![119, 100, 80, 60, 41, 25, 13, 5, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, -1, -1, 2, -1, 1, -2, 2, -109], ![0, 2, 1, -4, 2, -1, 3, -5, 138], ![0, -2, 0, 4, -3, 0, -1, 4, 0], ![1, 3, 2, -6, 5, -2, 1, -2, 0], ![-1, -3, -2, 5, -2, 0, 3, 1, 0], ![-1, 1, -1, 0, -3, 6, -9, 3, 0], ![0, 0, 0, 0, 1, -4, 5, -5, 0], ![-1, -1, -1, 3, -4, 6, -6, 2, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![66516, 52538, 39011, 26385, 15336, 7218, 2482, 902, 2929], ![2760, 2180, 1619, 1095, 636, 299, 103, 38, 122], ![18768, 14824, 11008, 7446, 4328, 2037, 701, 255, 826], ![-13524, -10682, -7931, -5363, -3117, -1467, -504, -183, -596], ![14214, 11227, 8336, 5638, 3277, 1542, 530, 193, 626], ![24564, 19402, 14406, 9743, 5663, 2665, 916, 333, 1082], ![10488, 8284, 6151, 4160, 2418, 1138, 391, 142, 462], ![-295, -233, -173, -117, -68, -32, -11, -4, -13]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, 0, -1, -1], ![0, 2, -1, 0, -1, -1, 0], ![-1, -1, 2, 0, 0, 1, 0], ![-1, 0, 0, 2, 0, 1, 1], ![0, -1, 0, 0, 2, 0, 0], ![-1, -1, 1, 1, 0, 4, 0], ![-1, 0, 0, 1, 0, 0, 6]]
  G_red_eq_int := by decide +kernel
  M := 60
  M_pos := by decide +kernel
  c := ![30, 30, 15, 3, 2, 10, 300]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, 0, -1, -1], ![0, 2, -1, 0, -1, -1, 0], ![0, 0, 2, -1, -1, 0, -1], ![0, 0, 0, 5, -1, 2, 1], ![0, 0, 0, 0, 6, -2, -1], ![0, 0, 0, 0, 0, 4, -1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![1, 2, 0, -1, 1, 3, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 8, -2]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_4_10_B2_24. -/
theorem nonreflective_A1_1_1_4_10_B2_24 :
    (reflSubgroup cert_A1_1_1_4_10_B2_24.G_symm).index = 0 :=
  cert_A1_1_1_4_10_B2_24.horoball_nonreflective

/-- Rank 9 cusp certificate, 18 roots and 52 exact DFS nodes. -/
def cert_A1_1_1_4_10_B2_15 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 9, 17, 28, 41, 56, 72, 88], ![4, 2, 4, 9, 17, 28, 41, 56, 72], ![9, 4, 2, 4, 9, 17, 28, 41, 56], ![17, 9, 4, 2, 4, 9, 17, 28, 41], ![28, 17, 9, 4, 2, 4, 9, 17, 28], ![41, 28, 17, 9, 4, 2, 4, 9, 17], ![56, 41, 28, 17, 9, 4, 2, 4, 9], ![72, 56, 41, 28, 17, 9, 4, 2, 4], ![88, 72, 56, 41, 28, 17, 9, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, -1, -1, -1, 0, 2, 2, 4, -27], ![1, 2, 1, 2, 0, -3, -2, -7, 36], ![-1, -1, 1, 0, -1, 0, -1, 1, 0], ![0, 0, 0, -1, 2, -1, -1, 0, -2], ![-1, 0, -2, -1, -1, 3, 2, 4, 0], ![0, 0, 1, 0, 1, 1, 0, 0, 0], ![1, 0, 0, 1, -2, -2, 2, -1, 0], ![0, 0, 0, -1, 1, 2, -2, 3, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![1346, 1036, 725, 477, 270, 125, 63, 42, 104], ![812, 625, 438, 288, 163, 76, 38, 25, 62], ![-2080, -1601, -1122, -738, -418, -193, -96, -63, -157], ![-1016, -782, -548, -360, -204, -94, -47, -31, -77], ![204, 157, 110, 72, 41, 19, 9, 6, 15], ![-26, -20, -14, -9, -5, -2, -1, -1, -2], ![-508, -391, -274, -180, -102, -47, -23, -15, -38], ![-65, -50, -35, -23, -13, -6, -3, -2, -5]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, -1, 0, 0, 0], ![0, 2, 0, 0, -1, -1, -1], ![0, 0, 2, -1, 0, -1, -1], ![-1, 0, -1, 2, 0, 0, 0], ![0, -1, 0, 0, 2, 0, 1], ![0, -1, -1, 0, 0, 4, 1], ![0, -1, -1, 0, 1, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 372
  M_pos := by decide +kernel
  c := ![186, 186, 186, 93, 62, 1, 960]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, -1, 0, 0, 0], ![0, 2, 0, 0, -1, -1, -1], ![0, 0, 2, -1, 0, -1, -1], ![0, 0, 0, 2, 0, -1, -1], ![0, 0, 0, 0, 3, -1, 1], ![0, 0, 0, 0, 0, 31, -1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![3, 8, 9, 6, 4, 12, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 31, -1]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_4_10_B2_15. -/
theorem nonreflective_A1_1_1_4_10_B2_15 :
    (reflSubgroup cert_A1_1_1_4_10_B2_15.G_symm).index = 0 :=
  cert_A1_1_1_4_10_B2_15.horoball_nonreflective

/-- Rank 9 cusp certificate, 22 roots and 58 exact DFS nodes. -/
def cert_A1_1_1_6_8_B2_15 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 17, 25, 35, 44, 52], ![4, 2, 4, 8, 12, 17, 25, 35, 44], ![8, 4, 2, 4, 8, 12, 17, 25, 35], ![12, 8, 4, 2, 4, 8, 12, 17, 25], ![17, 12, 8, 4, 2, 4, 8, 12, 17], ![25, 17, 12, 8, 4, 2, 4, 8, 12], ![35, 25, 17, 12, 8, 4, 2, 4, 8], ![44, 35, 25, 17, 12, 8, 4, 2, 4], ![52, 44, 35, 25, 17, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, -2, 1, 1, 1, -3, 6, 3, -23], ![0, 2, -1, -1, -1, 2, -4, 1, 29], ![0, 1, 0, 0, -1, 3, -6, -8, 0], ![1, 0, -2, -1, 1, 2, -3, -2, 0], ![-1, 0, 2, 1, 0, -3, 3, 4, 0], ![-1, 0, 0, -1, -1, -1, 6, 3, 0], ![0, -3, 1, 2, 2, -5, 6, 5, 0], ![0, 1, 1, -1, -1, 0, 2, 3, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![-1624, -1288, -1011, -693, -375, -198, -160, -140, -120], ![-841, -667, -523, -359, -195, -103, -82, -71, -61], ![-1798, -1426, -1120, -769, -417, -220, -177, -155, -132], ![-2407, -1909, -1498, -1027, -557, -294, -236, -206, -176], ![-2059, -1633, -1282, -880, -478, -252, -202, -176, -150], ![-1131, -897, -704, -483, -262, -138, -111, -97, -83], ![174, 138, 108, 74, 40, 21, 17, 15, 13], ![-82, -65, -51, -35, -19, -10, -8, -7, -6]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, 0, -1, -1], ![-1, 2, 0, 1, 0, 0, 0], ![-1, 0, 2, 0, 0, 0, 0], ![-1, 1, 0, 2, 0, 0, 1], ![0, 0, 0, 0, 2, -1, -1], ![-1, 0, 0, 0, -1, 4, 2], ![-1, 0, 0, 1, -1, 2, 4]]
  G_red_eq_int := by decide +kernel
  M := 1380
  M_pos := by decide +kernel
  c := ![690, 230, 115, 69, 690, 6, 2880]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, 0, -1, -1], ![0, 3, -1, 1, 0, -1, -1], ![0, 0, 4, -1, 0, -2, -2], ![0, 0, 0, 5, 0, -2, 2], ![0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, 0, 23, 7], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![12, 4, 6, 4, 5, 10, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 23, 7]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_6_8_B2_15. -/
theorem nonreflective_A1_1_1_6_8_B2_15 :
    (reflSubgroup cert_A1_1_1_6_8_B2_15.G_symm).index = 0 :=
  cert_A1_1_1_6_8_B2_15.horoball_nonreflective

/-- Rank 9 cusp certificate, 26 roots and 80 exact DFS nodes. -/
def cert_A1_1_1_4_8_B2_30 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 5, 13, 24, 36, 47, 55, 59, 59], ![5, 2, 5, 13, 24, 36, 47, 55, 59], ![13, 5, 2, 5, 13, 24, 36, 47, 55], ![24, 13, 5, 2, 5, 13, 24, 36, 47], ![36, 24, 13, 5, 2, 5, 13, 24, 36], ![47, 36, 24, 13, 5, 2, 5, 13, 24], ![55, 47, 36, 24, 13, 5, 2, 5, 13], ![59, 55, 47, 36, 24, 13, 5, 2, 5], ![59, 59, 55, 47, 36, 24, 13, 5, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 1, -1, 0, 0, 0, 0, 1, 11], ![-1, -3, 2, -1, -1, 2, -4, -3, -12], ![0, 4, 0, 1, 1, -4, 8, 3, 0], ![0, -4, -3, 1, 1, 2, -5, 0, 0], ![0, 4, 4, -3, -2, 1, -1, -4, 0], ![0, -3, -4, 5, 2, -2, 6, 6, 0], ![0, 1, 3, -5, -2, 2, -8, -4, 0], ![-1, 0, -1, 3, 3, -2, 8, 2, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![-564, -517, -437, -334, -222, -120, -46, -14, -33], ![-1944, -1782, -1508, -1154, -768, -415, -159, -48, -114], ![-2652, -2431, -2057, -1574, -1048, -567, -218, -66, -155], ![-948, -869, -735, -562, -374, -202, -77, -23, -56], ![1476, 1353, 1145, 877, 585, 317, 122, 37, 86], ![1488, 1364, 1154, 883, 588, 318, 122, 37, 87], ![-48, -44, -37, -28, -18, -9, -3, -1, -3], ![-121, -111, -94, -72, -48, -26, -10, -3, -7]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, 0, 0, -1], ![0, 2, -1, -1, 0, 0, -1], ![-1, -1, 2, 0, 0, 0, 1], ![0, -1, 0, 2, 0, 0, 1], ![0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, -1, 2, 1], ![-1, -1, 1, 1, -1, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 60
  M_pos := by decide +kernel
  c := ![30, 30, 15, 3, 30, 10, 128]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, 0, 0, -1], ![0, 2, -1, -1, 0, 0, -1], ![0, 0, 2, -1, 0, 0, 0], ![0, 0, 0, 5, 0, 0, 2], ![0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, 0, 3, 1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![6, 3, -3, -6, 5, -5, 15]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 32]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_4_8_B2_30. -/
theorem nonreflective_A1_1_1_4_8_B2_30 :
    (reflSubgroup cert_A1_1_1_4_8_B2_30.G_symm).index = 0 :=
  cert_A1_1_1_4_8_B2_30.horoball_nonreflective

/-- Rank 9 cusp certificate, 26 roots and 84 exact DFS nodes. -/
def cert_A1_1_1_4_8_B2_15 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 5, 8, 12, 17, 23, 29, 35], ![3, 2, 3, 5, 8, 12, 17, 23, 29], ![5, 3, 2, 3, 5, 8, 12, 17, 23], ![8, 5, 3, 2, 3, 5, 8, 12, 17], ![12, 8, 5, 3, 2, 3, 5, 8, 12], ![17, 12, 8, 5, 3, 2, 3, 5, 8], ![23, 17, 12, 8, 5, 3, 2, 3, 5], ![29, 23, 17, 12, 8, 5, 3, 2, 3], ![35, 29, 23, 17, 12, 8, 5, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, 0, 0, -2, -1, -1, 0, 23], ![0, -1, 0, 0, 2, 0, 1, -1, -29], ![0, 1, 0, 0, 1, 2, 0, 2, 0], ![0, 1, 0, 0, 0, 0, 0, -2, 0], ![1, 0, -1, 1, 1, 1, 2, 3, 0], ![-1, -1, 1, -2, -1, -1, -1, -1, 0], ![-1, -1, 1, 1, -4, -3, -2, -2, 0], ![0, 0, 1, -1, 0, -2, -1, -2, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![580, 460, 350, 249, 166, 92, 46, 28, 28], ![-1624, -1288, -978, -695, -463, -257, -128, -77, -78], ![-609, -483, -367, -261, -174, -97, -48, -29, -29], ![-174, -138, -105, -75, -50, -28, -14, -8, -8], ![-493, -391, -297, -211, -141, -78, -39, -24, -24], ![-609, -483, -367, -260, -173, -96, -48, -29, -29], ![290, 230, 175, 124, 83, 46, 23, 14, 14], ![-63, -50, -38, -27, -18, -10, -5, -3, -3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, 0, 0, -1, -1], ![0, 2, -1, -1, -1, 0, -1], ![0, -1, 2, 0, 0, 0, 0], ![0, -1, 0, 2, 1, 0, 0], ![0, -1, 0, 1, 2, 0, 1], ![-1, 0, 0, 0, 0, 2, 1], ![-1, -1, 0, 0, 1, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 60
  M_pos := by decide +kernel
  c := ![30, 30, 10, 5, 3, 10, 128]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, 0, 0, -1, -1], ![0, 2, -1, -1, -1, 0, -1], ![0, 0, 3, -1, -1, 0, -1], ![0, 0, 0, 4, 1, 0, -2], ![0, 0, 0, 0, 5, 0, 2], ![0, 0, 0, 0, 0, 3, 1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![5, 12, 6, 9, -6, -5, 15]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 32]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_4_8_B2_15. -/
theorem nonreflective_A1_1_1_4_8_B2_15 :
    (reflSubgroup cert_A1_1_1_4_8_B2_15.G_symm).index = 0 :=
  cert_A1_1_1_4_8_B2_15.horoball_nonreflective

/-- Rank 9 cusp certificate, 42 roots and 120 exact DFS nodes. -/
def cert_A1_1_1_3_8_B2_30 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 17, 23, 27, 28, 28], ![4, 2, 4, 8, 12, 17, 23, 27, 28], ![8, 4, 2, 4, 8, 12, 17, 23, 27], ![12, 8, 4, 2, 4, 8, 12, 17, 23], ![17, 12, 8, 4, 2, 4, 8, 12, 17], ![23, 17, 12, 8, 4, 2, 4, 8, 12], ![27, 23, 17, 12, 8, 4, 2, 4, 8], ![28, 27, 23, 17, 12, 8, 4, 2, 4], ![28, 28, 27, 23, 17, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, -1, 1, 0, 1, 1, 1, 0, 14], ![1, 2, -2, -1, -2, -1, -2, -3, -14], ![-1, -1, 1, 3, -1, -1, 2, 1, 1], ![0, 0, -1, -3, 3, 2, 0, 4, 0], ![0, 1, 2, 1, -2, -3, -3, -3, 0], ![0, -2, -2, 1, 2, 4, 5, 2, 0], ![0, 1, 3, -3, 0, -2, -6, -1, 0], ![0, 0, -3, 3, -2, 0, 4, -2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![59, 64, 70, 65, 51, 40, 31, 17, 6], ![-115, -125, -140, -131, -102, -83, -69, -40, -15], ![231, 251, 280, 261, 204, 165, 135, 77, 29], ![-162, -176, -196, -181, -140, -114, -94, -53, -20], ![278, 302, 336, 312, 243, 197, 161, 91, 34], ![-277, -301, -336, -313, -244, -198, -163, -93, -35], ![127, 138, 154, 143, 111, 90, 74, 42, 16], ![24, 26, 29, 27, 21, 17, 14, 8, 3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, -1, 0, -1], ![0, 2, -1, 0, 0, -1, -1], ![-1, -1, 2, 0, 0, 0, 1], ![-1, 0, 0, 2, 1, 0, 1], ![-1, 0, 0, 1, 2, 0, 0], ![0, -1, 0, 0, 0, 2, 1], ![-1, -1, 1, 1, 0, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 420
  M_pos := by decide +kernel
  c := ![210, 210, 105, 21, 14, 10, 960]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, -1, 0, -1], ![0, 2, -1, 0, 0, -1, -1], ![0, 0, 2, -1, -1, -1, 0], ![0, 0, 0, 5, 1, -1, 2], ![0, 0, 0, 0, 6, -1, -3], ![0, 0, 0, 0, 0, 7, 3], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 1, -2, -4, 3, -3, 7]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_3_8_B2_30. -/
theorem nonreflective_A1_1_1_3_8_B2_30 :
    (reflSubgroup cert_A1_1_1_3_8_B2_30.G_symm).index = 0 :=
  cert_A1_1_1_3_8_B2_30.horoball_nonreflective

/-- Rank 9 cusp certificate, 42 roots and 120 exact DFS nodes. -/
def cert_A1_1_1_3_8_B2_20 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 5, 8, 12, 16, 20, 24, 27], ![3, 2, 3, 5, 8, 12, 16, 20, 24], ![5, 3, 2, 3, 5, 8, 12, 16, 20], ![8, 5, 3, 2, 3, 5, 8, 12, 16], ![12, 8, 5, 3, 2, 3, 5, 8, 12], ![16, 12, 8, 5, 3, 2, 3, 5, 8], ![20, 16, 12, 8, 5, 3, 2, 3, 5], ![24, 20, 16, 12, 8, 5, 3, 2, 3], ![27, 24, 20, 16, 12, 8, 5, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, 0, 0, 1, 0, 0, -2, -19], ![0, 1, 0, 0, -2, -1, 0, 3, 22], ![0, -2, 0, 0, 0, 2, 1, 0, 0], ![0, 1, -1, 0, 2, -1, -2, -1, 0], ![1, 0, 2, 0, -1, 1, 1, 0, 0], ![-1, 0, -1, 1, 0, -2, 0, 1, 0], ![-1, 0, 0, -2, 0, 1, 1, -1, 0], ![0, 0, 0, 0, 1, -1, -2, -3, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![-638, -551, -439, -326, -226, -126, -63, -38, -37], ![506, 437, 348, 259, 180, 100, 50, 30, 30], ![-726, -627, -499, -371, -257, -143, -72, -43, -42], ![88, 76, 61, 46, 32, 18, 9, 5, 5], ![-352, -304, -242, -180, -125, -70, -35, -21, -20], ![-572, -494, -393, -292, -202, -112, -56, -34, -34], ![528, 456, 363, 270, 187, 104, 52, 31, 31], ![-51, -44, -35, -26, -18, -10, -5, -3, -3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, -1, -1, -1], ![0, 2, -1, -1, 0, 0, -1], ![-1, -1, 2, 0, 0, 0, 1], ![0, -1, 0, 2, 0, 0, 0], ![-1, 0, 0, 0, 2, 1, 0], ![-1, 0, 0, 0, 1, 2, 1], ![-1, -1, 1, 0, 0, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 420
  M_pos := by decide +kernel
  c := ![210, 210, 105, 21, 14, 10, 960]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, -1, -1, -1], ![0, 2, -1, -1, 0, 0, -1], ![0, 0, 2, -1, -1, -1, 0], ![0, 0, 0, 5, -1, -1, -2], ![0, 0, 0, 0, 6, 1, -3], ![0, 0, 0, 0, 0, 7, 3], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![5, 6, 2, 3, 4, -3, 7]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_3_8_B2_20. -/
theorem nonreflective_A1_1_1_3_8_B2_20 :
    (reflSubgroup cert_A1_1_1_3_8_B2_20.G_symm).index = 0 :=
  cert_A1_1_1_3_8_B2_20.horoball_nonreflective

/-- Rank 9 cusp certificate, 42 roots and 120 exact DFS nodes. -/
def cert_A1_1_1_4_5_B2_30 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 9, 15, 20, 23, 24, 24, 24], ![4, 2, 4, 9, 15, 20, 23, 24, 24], ![9, 4, 2, 4, 9, 15, 20, 23, 24], ![15, 9, 4, 2, 4, 9, 15, 20, 23], ![20, 15, 9, 4, 2, 4, 9, 15, 20], ![23, 20, 15, 9, 4, 2, 4, 9, 15], ![24, 23, 20, 15, 9, 4, 2, 4, 9], ![24, 24, 23, 20, 15, 9, 4, 2, 4], ![24, 24, 24, 23, 20, 15, 9, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, 0, 0, 0, 0, 1, 2, -1], ![0, 0, 0, -1, 1, 1, -2, -5, 1], ![1, 0, 1, 2, -2, -3, 3, 5, 0], ![-1, 0, 0, -2, 1, 3, -3, -2, 0], ![0, 0, -2, 1, 0, 0, 2, -2, 0], ![0, 1, 2, 0, 0, -3, -1, 4, 0], ![0, -2, -2, 0, 0, 3, -1, -3, 0], ![0, 1, 2, 0, 0, -1, 2, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![-13, -13, -14, -15, -15, -13, -9, -4, -1], ![-8, -8, -9, -10, -10, -8, -5, -2, -1], ![-24, -24, -26, -28, -27, -22, -14, -6, -2], ![7, 7, 8, 10, 11, 10, 7, 4, 2], ![-6, -6, -6, -6, -6, -5, -3, -1, 0], ![9, 9, 10, 11, 11, 9, 6, 3, 1], ![5, 5, 6, 7, 7, 6, 4, 2, 1], ![18, 19, 22, 25, 25, 21, 14, 7, 3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, -1, -1, -1], ![0, 2, -1, 0, 0, 0, -1], ![-1, -1, 2, 0, 0, 0, 1], ![-1, 0, 0, 2, 1, 1, 1], ![-1, 0, 0, 1, 2, 1, 0], ![-1, 0, 0, 1, 1, 2, 1], ![-1, -1, 1, 1, 0, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 420
  M_pos := by decide +kernel
  c := ![210, 210, 105, 21, 14, 10, 960]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, -1, -1, -1], ![0, 2, -1, 0, 0, 0, -1], ![0, 0, 2, -1, -1, -1, 0], ![0, 0, 0, 5, 1, 1, 2], ![0, 0, 0, 0, 6, 1, -3], ![0, 0, 0, 0, 0, 7, 3], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 3, -1, -3, 4, -3, 7]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_4_5_B2_30. -/
theorem nonreflective_A1_1_1_4_5_B2_30 :
    (reflSubgroup cert_A1_1_1_4_5_B2_30.G_symm).index = 0 :=
  cert_A1_1_1_4_5_B2_30.horoball_nonreflective

/-- Rank 9 cusp certificate, 42 roots and 120 exact DFS nodes. -/
def cert_A1_1_1_4_5_B2_24 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 5, 7, 9, 12, 16, 20, 23], ![3, 2, 3, 5, 7, 9, 12, 16, 20], ![5, 3, 2, 3, 5, 7, 9, 12, 16], ![7, 5, 3, 2, 3, 5, 7, 9, 12], ![9, 7, 5, 3, 2, 3, 5, 7, 9], ![12, 9, 7, 5, 3, 2, 3, 5, 7], ![16, 12, 9, 7, 5, 3, 2, 3, 5], ![20, 16, 12, 9, 7, 5, 3, 2, 3], ![23, 20, 16, 12, 9, 7, 5, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, 1, -1, 0, -1, -1, 1, -5], ![0, 0, -2, 1, 0, 2, 2, 0, 6], ![0, 0, 1, 0, 0, -1, -2, -3, 0], ![0, 1, 0, 0, -1, -1, 1, 2, 0], ![0, -2, -1, 1, 2, 2, 1, 1, 0], ![1, 1, 2, 0, -2, -1, -1, -4, 0], ![-1, 0, -1, -1, 1, -1, 1, 4, 0], ![-1, 0, 0, -1, 2, 2, -2, 1, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![210, 175, 135, 104, 81, 59, 32, 14, 13], ![-36, -30, -23, -17, -13, -9, -5, -2, -2], ![30, 25, 20, 16, 12, 8, 4, 2, 2], ![180, 150, 116, 89, 70, 51, 28, 12, 11], ![-18, -15, -12, -9, -7, -5, -3, -1, -1], ![108, 90, 69, 53, 42, 31, 17, 7, 7], ![-78, -65, -50, -38, -30, -22, -12, -5, -5], ![-47, -39, -30, -23, -18, -13, -7, -3, -3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1, -1, -1], ![-1, 2, 0, 0, 0, 0, 0], ![-1, 0, 2, 1, 1, 1, 0], ![-1, 0, 1, 2, 1, 1, 1], ![-1, 0, 1, 1, 2, 1, 0], ![-1, 0, 1, 1, 1, 2, 1], ![-1, 0, 0, 1, 0, 1, 4]]
  G_red_eq_int := by decide +kernel
  M := 420
  M_pos := by decide +kernel
  c := ![210, 70, 35, 21, 14, 10, 960]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1, -1, -1], ![0, 3, -1, -1, -1, -1, -1], ![0, 0, 4, 1, 1, 1, -2], ![0, 0, 0, 5, 1, 1, 2], ![0, 0, 0, 0, 6, 1, -3], ![0, 0, 0, 0, 0, 7, 3], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![6, 3, 4, -3, 4, -3, 7]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_4_5_B2_24. -/
theorem nonreflective_A1_1_1_4_5_B2_24 :
    (reflSubgroup cert_A1_1_1_4_5_B2_24.G_symm).index = 0 :=
  cert_A1_1_1_4_5_B2_24.horoball_nonreflective

/-- Rank 9 cusp certificate, 10 roots and 30 exact DFS nodes. -/
def cert_A1_1_1_7_B2_2_2_6_10 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 3, 4, 5, 7, 9, 12, 16, 20], ![3, 2, 3, 4, 5, 7, 9, 12, 16], ![4, 3, 2, 3, 4, 5, 7, 9, 12], ![5, 4, 3, 2, 3, 4, 5, 7, 9], ![7, 5, 4, 3, 2, 3, 4, 5, 7], ![9, 7, 5, 4, 3, 2, 3, 4, 5], ![12, 9, 7, 5, 4, 3, 2, 3, 4], ![16, 12, 9, 7, 5, 4, 3, 2, 3], ![20, 16, 12, 9, 7, 5, 4, 3, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, 0, 0, 0, 1, 1, 1, -13], ![0, 0, 0, 0, 0, -1, -2, 0, 17], ![0, 0, 0, -1, 0, 0, 1, -2, 0], ![1, 1, 0, 1, 0, -2, -1, 0, 0], ![-1, -1, 1, 0, 0, 1, 1, 0, 0], ![0, 0, -1, 1, 0, 1, -1, 0, 0], ![0, -1, 0, -1, 1, 0, 2, 0, 0], ![-1, 0, -1, 1, -2, 2, 0, 2, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, -1], ![-578, -442, -335, -259, -168, -122, -92, -46, -45], ![-136, -104, -79, -61, -39, -29, -22, -11, -11], ![-102, -78, -59, -45, -29, -21, -16, -8, -8], ![-272, -208, -158, -122, -79, -57, -43, -22, -21], ![-238, -182, -138, -107, -69, -50, -38, -19, -19], ![-204, -156, -118, -91, -59, -43, -32, -16, -16], ![-51, -39, -30, -23, -15, -11, -8, -4, -4], ![-38, -29, -22, -17, -11, -8, -6, -3, -3]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, -1, -1, -1, 0], ![0, 2, 0, 0, -1, -1, 0], ![0, 0, 2, 0, 0, 0, 0], ![-1, 0, 0, 2, 0, 1, 0], ![-1, -1, 0, 0, 4, 1, 1], ![-1, -1, 0, 1, 1, 4, 1], ![0, 0, 0, 0, 1, 1, 6]]
  G_red_eq_int := by decide +kernel
  M := 102
  M_pos := by decide +kernel
  c := ![51, 51, 204, 17, 1, 32, 544]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, -1, -1, -1, 0], ![0, 2, 0, 0, -1, -1, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 3, -1, 1, 0], ![0, 0, 0, 0, 17, 1, 6], ![0, 0, 0, 0, 0, 3, 1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![4, 3, 0, 2, 6, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 17, 1, 6]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_7_B2_2_2_6_10. -/
theorem nonreflective_A1_1_1_7_B2_2_2_6_10 :
    (reflSubgroup cert_A1_1_1_7_B2_2_2_6_10.G_symm).index = 0 :=
  cert_A1_1_1_7_B2_2_2_6_10.horoball_nonreflective

/-- Rank 7 cusp certificate, 20 roots and 46 exact DFS nodes. -/
def cert_A1_1_1_5_B2_3_12 : HoroballCert 7 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 11, 13, 17, 0], ![4, 2, 4, 8, 11, 13, 2], ![8, 4, 2, 4, 8, 11, 6], ![11, 8, 4, 2, 4, 8, 9], ![13, 11, 8, 4, 2, 4, 11], ![17, 13, 11, 8, 4, 2, 15], ![0, 2, 6, 9, 11, 15, -2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![0, 0, -2, 1, -1, 2, 0], ![0, -1, 0, -1, -2, 5, 0], ![1, 1, 1, 1, 3, -10, 0], ![-1, 0, 0, -1, -2, 8, 0], ![0, -2, -2, 2, -1, 0, 0], ![0, 1, 1, -1, 1, -1, 0], ![-1, 0, 0, 0, 0, 0, -1]]
  U_inv := Matrix.of ![![3, 6, 8, 7, 7, 12, 0], ![0, -1, -1, -1, -2, -3, 0], ![0, 1, 2, 2, 1, 1, 0], ![1, 2, 4, 4, 3, 4, 0], ![2, 4, 6, 6, 7, 12, 0], ![1, 2, 3, 3, 3, 5, 0], ![-3, -6, -8, -7, -7, -12, -1]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1], ![-1, 2, 0, 1, 0], ![-1, 0, 2, 0, 0], ![-1, 1, 0, 2, 0], ![-1, 0, 0, 0, 6]]
  G_red_eq_int := by decide +kernel
  M := 60
  M_pos := by decide +kernel
  c := ![30, 10, 5, 3, 288]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1], ![0, 3, -1, 1, -1], ![0, 0, 4, -1, -2], ![0, 0, 0, 5, -2], ![0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![6, 2, 3, 2, 5]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 24]
  v_tilde_eq := by decide +kernel
  short_check := by decide +kernel

/-- Unconditional nonreflectivity of the exact lattice used by A1_1_1_5_B2_3_12. -/
theorem nonreflective_A1_1_1_5_B2_3_12 :
    (reflSubgroup cert_A1_1_1_5_B2_3_12.G_symm).index = 0 :=
  cert_A1_1_1_5_B2_3_12.horoball_nonreflective



/-- Transport the unconditional horoball theorem along an exact equality of integer Gram matrices. -/
theorem nonreflective_of_horoball {n : ℕ} (C : HoroballCert n)
    {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G) (hCG : C.G = G) :
    (reflSubgroup hG).index = 0 := by
  subst G
  exact C.horoball_nonreflective

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_10_B2_6_12. -/
def latticeGram_A1_1_1_10_B2_6_12 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 13, 19, 23, 24].getD i.val 0)

theorem cert_A1_1_1_10_B2_6_12_gram_eq :
    cert_A1_1_1_10_B2_6_12.G = latticeGram_A1_1_1_10_B2_6_12 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_10_B2_6_12
    (hG : (latticeGram_A1_1_1_10_B2_6_12).transpose = latticeGram_A1_1_1_10_B2_6_12) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_10_B2_6_12 hG cert_A1_1_1_10_B2_6_12_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_8_B2_18. -/
def latticeGram_A1_1_1_8_B2_18 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 7, 5, 5, 7].getD i.val 0)

theorem cert_A1_1_1_8_B2_18_gram_eq :
    cert_A1_1_1_8_B2_18.G = latticeGram_A1_1_1_8_B2_18 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_8_B2_18
    (hG : (latticeGram_A1_1_1_8_B2_18).transpose = latticeGram_A1_1_1_8_B2_18) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_8_B2_18 hG cert_A1_1_1_8_B2_18_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_8_B2_6_12. -/
def latticeGram_A1_1_1_8_B2_6_12 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 4, 5, 7, 8, 8].getD i.val 0)

theorem cert_A1_1_1_8_B2_6_12_gram_eq :
    cert_A1_1_1_8_B2_6_12.G = latticeGram_A1_1_1_8_B2_6_12 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_8_B2_6_12
    (hG : (latticeGram_A1_1_1_8_B2_6_12).transpose = latticeGram_A1_1_1_8_B2_6_12) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_8_B2_6_12 hG cert_A1_1_1_8_B2_6_12_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_5_B2_9. -/
def latticeGram_A1_1_1_5_B2_9 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 4, 5, 7, 9, 11].getD i.val 0)

theorem cert_A1_1_1_5_B2_9_gram_eq :
    cert_A1_1_1_5_B2_9.G = latticeGram_A1_1_1_5_B2_9 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_5_B2_9
    (hG : (latticeGram_A1_1_1_5_B2_9).transpose = latticeGram_A1_1_1_5_B2_9) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_5_B2_9 hG cert_A1_1_1_5_B2_9_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_3_4_B2_18. -/
def latticeGram_A1_1_1_3_4_B2_18 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 5, 7, 8, 8, 7].getD i.val 0)

theorem cert_A1_1_1_3_4_B2_18_gram_eq :
    cert_A1_1_1_3_4_B2_18.G = latticeGram_A1_1_1_3_4_B2_18 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_3_4_B2_18
    (hG : (latticeGram_A1_1_1_3_4_B2_18).transpose = latticeGram_A1_1_1_3_4_B2_18) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_3_4_B2_18 hG cert_A1_1_1_3_4_B2_18_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_18_B2_7. -/
def latticeGram_A1_18_B2_7 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 4, 5, 7, 8, 9].getD i.val 0)

theorem cert_A1_18_B2_7_gram_eq :
    cert_A1_18_B2_7.G = latticeGram_A1_18_B2_7 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_18_B2_7
    (hG : (latticeGram_A1_18_B2_7).transpose = latticeGram_A1_18_B2_7) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_18_B2_7 hG cert_A1_18_B2_7_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_18_B2_3_5. -/
def latticeGram_A1_18_B2_3_5 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 8, 7, 5].getD i.val 0)

theorem cert_A1_18_B2_3_5_gram_eq :
    cert_A1_18_B2_3_5.G = latticeGram_A1_18_B2_3_5 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_18_B2_3_5
    (hG : (latticeGram_A1_18_B2_3_5).transpose = latticeGram_A1_18_B2_3_5) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_18_B2_3_5 hG cert_A1_18_B2_3_5_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_14_B2_3_12. -/
def latticeGram_A1_14_B2_3_12 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 15, 20, 23, 24].getD i.val 0)

theorem cert_A1_14_B2_3_12_gram_eq :
    cert_A1_14_B2_3_12.G = latticeGram_A1_14_B2_3_12 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_14_B2_3_12
    (hG : (latticeGram_A1_14_B2_3_12).transpose = latticeGram_A1_14_B2_3_12) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_14_B2_3_12 hG cert_A1_14_B2_3_12_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_14_B2_3_5. -/
def latticeGram_A1_14_B2_3_5 : Matrix (Fin 7) (Fin 7) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 5, 12, 19, 23, 23, 20].getD i.val 0)

theorem cert_A1_14_B2_3_5_gram_eq :
    cert_A1_14_B2_3_5.G = latticeGram_A1_14_B2_3_5 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_14_B2_3_5
    (hG : (latticeGram_A1_14_B2_3_5).transpose = latticeGram_A1_14_B2_3_5) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_14_B2_3_5 hG cert_A1_14_B2_3_5_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_18_B2_30. -/
def latticeGram_A1_1_1_18_B2_30 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 5, 12, 20, 28, 35, 39, 40, 40].getD i.val 0)

theorem cert_A1_1_1_18_B2_30_gram_eq :
    cert_A1_1_1_18_B2_30.G = latticeGram_A1_1_1_18_B2_30 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_18_B2_30
    (hG : (latticeGram_A1_1_1_18_B2_30).transpose = latticeGram_A1_1_1_18_B2_30) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_18_B2_30 hG cert_A1_1_1_18_B2_30_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_18_B2_24. -/
def latticeGram_A1_1_1_18_B2_24 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 9, 13, 19, 24, 29, 35].getD i.val 0)

theorem cert_A1_1_1_18_B2_24_gram_eq :
    cert_A1_1_1_18_B2_24.G = latticeGram_A1_1_1_18_B2_24 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_18_B2_24
    (hG : (latticeGram_A1_1_1_18_B2_24).transpose = latticeGram_A1_1_1_18_B2_24) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_18_B2_24 hG cert_A1_1_1_18_B2_24_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_18_B2_20. -/
def latticeGram_A1_1_1_18_B2_20 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 13, 19, 24, 29, 35, 40].getD i.val 0)

theorem cert_A1_1_1_18_B2_20_gram_eq :
    cert_A1_1_1_18_B2_20.G = latticeGram_A1_1_1_18_B2_20 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_18_B2_20
    (hG : (latticeGram_A1_1_1_18_B2_20).transpose = latticeGram_A1_1_1_18_B2_20) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_18_B2_20 hG cert_A1_1_1_18_B2_20_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_4_12_B2_30. -/
def latticeGram_A1_1_1_4_12_B2_30 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 5, 12, 19, 23, 23, 20, 17, 17].getD i.val 0)

theorem cert_A1_1_1_4_12_B2_30_gram_eq :
    cert_A1_1_1_4_12_B2_30.G = latticeGram_A1_1_1_4_12_B2_30 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_4_12_B2_30
    (hG : (latticeGram_A1_1_1_4_12_B2_30).transpose = latticeGram_A1_1_1_4_12_B2_30) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_4_12_B2_30 hG cert_A1_1_1_4_12_B2_30_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_4_12_B2_15. -/
def latticeGram_A1_1_1_4_12_B2_15 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 4, 5, 7, 9, 12, 15, 17].getD i.val 0)

theorem cert_A1_1_1_4_12_B2_15_gram_eq :
    cert_A1_1_1_4_12_B2_15.G = latticeGram_A1_1_1_4_12_B2_15 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_4_12_B2_15
    (hG : (latticeGram_A1_1_1_4_12_B2_15).transpose = latticeGram_A1_1_1_4_12_B2_15) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_4_12_B2_15 hG cert_A1_1_1_4_12_B2_15_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_4_10_B2_24. -/
def latticeGram_A1_1_1_4_10_B2_24 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 5, 13, 25, 41, 60, 80, 100, 119].getD i.val 0)

theorem cert_A1_1_1_4_10_B2_24_gram_eq :
    cert_A1_1_1_4_10_B2_24.G = latticeGram_A1_1_1_4_10_B2_24 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_4_10_B2_24
    (hG : (latticeGram_A1_1_1_4_10_B2_24).transpose = latticeGram_A1_1_1_4_10_B2_24) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_4_10_B2_24 hG cert_A1_1_1_4_10_B2_24_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_4_10_B2_15. -/
def latticeGram_A1_1_1_4_10_B2_15 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 17, 28, 41, 56, 72, 88].getD i.val 0)

theorem cert_A1_1_1_4_10_B2_15_gram_eq :
    cert_A1_1_1_4_10_B2_15.G = latticeGram_A1_1_1_4_10_B2_15 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_4_10_B2_15
    (hG : (latticeGram_A1_1_1_4_10_B2_15).transpose = latticeGram_A1_1_1_4_10_B2_15) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_4_10_B2_15 hG cert_A1_1_1_4_10_B2_15_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_6_8_B2_15. -/
def latticeGram_A1_1_1_6_8_B2_15 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 17, 25, 35, 44, 52].getD i.val 0)

theorem cert_A1_1_1_6_8_B2_15_gram_eq :
    cert_A1_1_1_6_8_B2_15.G = latticeGram_A1_1_1_6_8_B2_15 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_6_8_B2_15
    (hG : (latticeGram_A1_1_1_6_8_B2_15).transpose = latticeGram_A1_1_1_6_8_B2_15) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_6_8_B2_15 hG cert_A1_1_1_6_8_B2_15_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_4_8_B2_30. -/
def latticeGram_A1_1_1_4_8_B2_30 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 5, 13, 24, 36, 47, 55, 59, 59].getD i.val 0)

theorem cert_A1_1_1_4_8_B2_30_gram_eq :
    cert_A1_1_1_4_8_B2_30.G = latticeGram_A1_1_1_4_8_B2_30 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_4_8_B2_30
    (hG : (latticeGram_A1_1_1_4_8_B2_30).transpose = latticeGram_A1_1_1_4_8_B2_30) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_4_8_B2_30 hG cert_A1_1_1_4_8_B2_30_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_4_8_B2_15. -/
def latticeGram_A1_1_1_4_8_B2_15 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 5, 8, 12, 17, 23, 29, 35].getD i.val 0)

theorem cert_A1_1_1_4_8_B2_15_gram_eq :
    cert_A1_1_1_4_8_B2_15.G = latticeGram_A1_1_1_4_8_B2_15 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_4_8_B2_15
    (hG : (latticeGram_A1_1_1_4_8_B2_15).transpose = latticeGram_A1_1_1_4_8_B2_15) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_4_8_B2_15 hG cert_A1_1_1_4_8_B2_15_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_3_8_B2_30. -/
def latticeGram_A1_1_1_3_8_B2_30 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 17, 23, 27, 28, 28].getD i.val 0)

theorem cert_A1_1_1_3_8_B2_30_gram_eq :
    cert_A1_1_1_3_8_B2_30.G = latticeGram_A1_1_1_3_8_B2_30 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_3_8_B2_30
    (hG : (latticeGram_A1_1_1_3_8_B2_30).transpose = latticeGram_A1_1_1_3_8_B2_30) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_3_8_B2_30 hG cert_A1_1_1_3_8_B2_30_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_3_8_B2_20. -/
def latticeGram_A1_1_1_3_8_B2_20 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 5, 8, 12, 16, 20, 24, 27].getD i.val 0)

theorem cert_A1_1_1_3_8_B2_20_gram_eq :
    cert_A1_1_1_3_8_B2_20.G = latticeGram_A1_1_1_3_8_B2_20 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_3_8_B2_20
    (hG : (latticeGram_A1_1_1_3_8_B2_20).transpose = latticeGram_A1_1_1_3_8_B2_20) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_3_8_B2_20 hG cert_A1_1_1_3_8_B2_20_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_4_5_B2_30. -/
def latticeGram_A1_1_1_4_5_B2_30 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 15, 20, 23, 24, 24, 24].getD i.val 0)

theorem cert_A1_1_1_4_5_B2_30_gram_eq :
    cert_A1_1_1_4_5_B2_30.G = latticeGram_A1_1_1_4_5_B2_30 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_4_5_B2_30
    (hG : (latticeGram_A1_1_1_4_5_B2_30).transpose = latticeGram_A1_1_1_4_5_B2_30) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_4_5_B2_30 hG cert_A1_1_1_4_5_B2_30_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_4_5_B2_24. -/
def latticeGram_A1_1_1_4_5_B2_24 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 5, 7, 9, 12, 16, 20, 23].getD i.val 0)

theorem cert_A1_1_1_4_5_B2_24_gram_eq :
    cert_A1_1_1_4_5_B2_24.G = latticeGram_A1_1_1_4_5_B2_24 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_4_5_B2_24
    (hG : (latticeGram_A1_1_1_4_5_B2_24).transpose = latticeGram_A1_1_1_4_5_B2_24) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_4_5_B2_24 hG cert_A1_1_1_4_5_B2_24_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_7_B2_2_2_6_10. -/
def latticeGram_A1_1_1_7_B2_2_2_6_10 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 3, 4, 5, 7, 9, 12, 16, 20].getD i.val 0)

theorem cert_A1_1_1_7_B2_2_2_6_10_gram_eq :
    cert_A1_1_1_7_B2_2_2_6_10.G = latticeGram_A1_1_1_7_B2_2_2_6_10 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_7_B2_2_2_6_10
    (hG : (latticeGram_A1_1_1_7_B2_2_2_6_10).transpose = latticeGram_A1_1_1_7_B2_2_2_6_10) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_7_B2_2_2_6_10 hG cert_A1_1_1_7_B2_2_2_6_10_gram_eq

/-- Exact lattice from CuspReflectionData.thin_A1_1_1_5_B2_3_12. -/
def latticeGram_A1_1_1_5_B2_3_12 : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of (fun i j => ([[2, 4, 8, 11, 13, 17, 0], [4, 2, 4, 8, 11, 13, 2], [8, 4, 2, 4, 8, 11, 6], [11, 8, 4, 2, 4, 8, 9], [13, 11, 8, 4, 2, 4, 11], [17, 13, 11, 8, 4, 2, 15], [0, 2, 6, 9, 11, 15, -2]].getD i.val []).getD j.val 0)

theorem cert_A1_1_1_5_B2_3_12_gram_eq :
    cert_A1_1_1_5_B2_3_12.G = latticeGram_A1_1_1_5_B2_3_12 := by decide +kernel

/-- Nonreflectivity on the precise matrix expression consumed by the existing Cartan-path bridge. -/
theorem lattice_nonreflective_A1_1_1_5_B2_3_12
    (hG : (latticeGram_A1_1_1_5_B2_3_12).transpose = latticeGram_A1_1_1_5_B2_3_12) :
    (reflSubgroup hG).index = 0 :=
  nonreflective_of_horoball cert_A1_1_1_5_B2_3_12 hG cert_A1_1_1_5_B2_3_12_gram_eq

end HGM.Lorentzian.RemainingCuspData
