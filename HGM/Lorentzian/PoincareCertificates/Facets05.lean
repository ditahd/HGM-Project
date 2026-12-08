import HGM.Lorentzian.PoincareCertificates.DataVecs
import HGM.Lorentzian.PoincareCertificates.DataMats
import HGM.Lorentzian.PoincareCertificates.DataIndex

noncomputable section

open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PoincareCertFast

namespace HGM.Lorentzian.PoincareCertificates

set_option maxRecDepth 4000 in
theorem facets_05_ok : checkFacetsRange J_SMat S_SMat JS_SMat p_SVec fp_SVec xi_SVec allMatsTree ptTree rTree rfTree negPpairTree normTree invTree 915 178 = true := by decide +kernel

end HGM.Lorentzian.PoincareCertificates
