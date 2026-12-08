import HGM.Lorentzian.PoincareCertificates.DataVecs

noncomputable section

open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PoincareCertFast

namespace HGM.Lorentzian.PoincareCertificates

private abbrev rg := RidgeCert.genuine
private abbrev rn := RidgeCert.exactNonPd
private abbrev rk := RidgeCert.kkt
private abbrev rf := RidgeCert.farkas

private def r_1063_c0 : List (Nat × RidgeCert) := [(4264,rg),(4286,(rk true 0 true 7092 true 45595 [(204,27136),(858,1660),(938,207),(3486,12276),(3842,7766),(4362,6482)])),(4292,(rk true 0 true 22881 true 49952 [(198,23044),(858,21163),(2266,26479),(2374,3779),(3456,3824),(3580,10580)])),(4304,(rk true 0 true 105161 true 104416 [(270,52782),(1850,4233),(2266,40401),(2374,17056),(3450,84640),(3780,28483)])),(4316,(rk true 0 true 13114 true 33847 [(146,6246),(868,17940),(2266,19421),(3780,4546),(4056,3203),(4196,83)])),(4332,(rk true 0 true 103278 true 129024 [(316,885),(806,53901),(868,45237),(912,48833),(2374,39757),(3902,3668)])),(4344,rg),(4352,(rk true 0 true 1 true 1 [(858,1),(4344,1)])),(4362,rg),(4364,(rk true 0 true 48 true 110 [(146,110),(204,32),(858,31),(908,58),(4352,17)]))]
private def r_1063 : List (List (Nat × RidgeCert)) := [r_1063_c0]
private def r_1064_c0 : List (Nat × RidgeCert) := [(4270,(rk true 0 true 1 true 1 [(136,1),(159,1)])),(4301,(rk true 0 true 7043 true 33078 [(6,25120),(127,3620),(757,27446),(973,26104),(2763,6925),(3870,7390)])),(4337,(rk true 0 true 44100 true 18054 [(6,4995),(127,2551),(3306,41528),(3390,161),(3466,3269),(3897,23121)]))]
private def r_1064 : List (List (Nat × RidgeCert)) := [r_1064_c0]
private def r_1065_c0 : List (Nat × RidgeCert) := [(4280,(rk true 0 true 1520 true 12024 [(2,5053),(170,8743),(848,2167),(882,1584),(3444,660),(4238,341)])),(4312,(rk true 0 true 7785 true 7479 [(2,10885),(170,4524),(214,263),(300,4506),(3288,2550),(3514,1319)])),(4358,(rk true 0 true 547 true 429 [(2,471),(140,308),(240,121),(906,76),(3470,264),(4192,408)]))]
private def r_1065 : List (List (Nat × RidgeCert)) := [r_1065_c0]
private def r_1066_c0 : List (Nat × RidgeCert) := [(4286,(rk true 0 true 2767 true 34594 [(204,17720),(858,1147),(862,1979),(2424,2196),(3422,5473),(3678,9827)])),(4292,(rf false 1 false 1 [(198,1),(3382,1)])),(4304,(rk true 0 true 15024 true 62112 [(270,30372),(332,11124),(944,2935),(1850,3276),(2394,972),(3968,26028)])),(4316,(rk true 0 true 1 true 1 [(198,1),(3366,1)])),(4332,(rk true 0 true 1 true 1 [(198,1),(2424,1)])),(4344,rg),(4352,rg),(4362,rg),(4364,rg)]
private def r_1066 : List (List (Nat × RidgeCert)) := [r_1066_c0]
private def r_1067_c0 : List (Nat × RidgeCert) := [(4303,(rk true 0 true 2692 true 13081 [(0,50084),(2,33917),(312,3334),(759,15714),(975,13444),(3747,4144)])),(4339,(rk true 0 true 2194 true 37683 [(0,45748),(759,21360),(975,17298),(1904,3334),(3747,1376),(4303,21014)]))]
private def r_1067 : List (List (Nat × RidgeCert)) := [r_1067_c0]
private def r_1068 : List (List (Nat × RidgeCert)) := []
private def r_1069 : List (List (Nat × RidgeCert)) := []
private def r_1070_c0 : List (Nat × RidgeCert) := [(4312,(rk true 0 true 6313 true 996 [(2,937),(170,2669),(214,325),(1842,414),(3288,2067),(3432,2220)])),(4358,(rk true 0 true 16666 true 3774 [(2,18980),(140,9188),(170,10036),(978,4437),(1918,1952),(3432,7271)]))]
private def r_1070 : List (List (Nat × RidgeCert)) := [r_1070_c0]
private def r_1071_c0 : List (Nat × RidgeCert) := [(4294,(rk true 0 true 47847 true 8150 [(196,1845),(206,26576),(754,621),(2820,5255),(3420,4689),(3676,16352)])),(4306,(rk true 0 true 27069 true 15735 [(0,24638),(206,17644),(754,13237),(856,2910),(860,828),(3690,4431)])),(4318,(rk true 0 true 77928 true 55848 [(206,28085),(792,9671),(860,18319),(870,53952),(3420,15096),(3950,23736)])),(4334,(rk true 0 true 68891 true 18999 [(206,30948),(856,499),(860,7378),(3420,24291),(3490,15449),(4306,1390)])),(4346,(rk true 0 true 37104 true 4567 [(144,11196),(206,25620),(856,5328),(1838,1032),(4048,6840),(4254,871)])),(4354,(rk true 0 true 1 true 1 [(856,1),(3474,1)])),(4360,rg),(4366,(rk true 0 true 5520 true 237 [(144,992),(206,2784),(856,576),(860,889),(3420,1488),(4360,308)]))]
private def r_1071 : List (List (Nat × RidgeCert)) := [r_1071_c0]
private def r_1072_c0 : List (Nat × RidgeCert) := [(4296,(rk true 0 true 47 true 524 [(1,522),(9,349),(134,145),(787,200),(2214,1864),(3552,10)])),(4340,(rk true 0 true 320 true 448 [(129,36),(190,13),(803,19),(864,152),(2214,1984),(4348,300)])),(4348,(rk true 0 true 4608 true 1028 [(9,9088),(129,5719),(283,928),(864,2952),(2214,15328),(4242,1117)])),(4368,(rk true 0 true 2064 true 1751 [(9,2048),(458,2624),(931,727),(3952,2128),(4242,1500),(4348,164)]))]
private def r_1072 : List (List (Nat × RidgeCert)) := [r_1072_c0]
private def r_1073_c0 : List (Nat × RidgeCert) := [(4304,(rk true 0 true 5419 true 2705 [(198,4287),(238,206),(270,1931),(2266,1232),(2428,158),(4332,1773)])),(4316,(rk true 0 true 31525 true 10923 [(198,19636),(868,3400),(872,3236),(912,625),(3772,7221),(4332,9419)])),(4332,rg),(4344,(rk true 0 true 87465 true 20310 [(198,58632),(868,281),(1850,904),(2266,41186),(3780,15125),(4352,23060)])),(4352,rg),(4362,(rk true 0 true 1 true 1 [(868,1),(3382,1)])),(4364,(rk true 0 true 160562 true 74697 [(198,107109),(538,67917),(566,18880),(752,22631),(2394,55290),(4352,1867)]))]
private def r_1073 : List (List (Nat × RidgeCert)) := [r_1073_c0]
private def r_1074_c0 : List (Nat × RidgeCert) := [(4340,(rk true 0 true 608 true 51 [(9,83),(90,60),(134,395),(787,1),(2214,341),(3404,92)])),(4348,(rk true 0 true 503 true 33 [(1,185),(9,177),(134,248),(2214,958),(3359,110),(3404,51)])),(4368,(rk true 0 true 4947 true 586 [(1,7176),(9,1141),(134,2123),(294,333),(2214,10742),(3952,83)]))]
private def r_1074 : List (List (Nat × RidgeCert)) := [r_1074_c0]
private def r_1075_c0 : List (Nat × RidgeCert) := [(4321,(rf false 31775604 false 5981628 [(3,14412036),(972,5006667),(1585,21167),(1786,14362731),(2135,57984),(2158,1798801),(2367,32527848),(3567,159919)])),(4324,(rk false 14470331 true 56943647 true 22448511 [(756,16666912),(3644,43069955),(4104,24953973),(4164,15294203)])),(4336,rg)]
private def r_1075 : List (List (Nat × RidgeCert)) := [r_1075_c0]
private def r_1076_c0 : List (Nat × RidgeCert) := [(4316,(rk true 0 true 1116 true 3384 [(306,1776),(752,384),(944,371),(3696,1092),(3780,192),(3968,744)])),(4332,(rk true 0 true 29060 true 19257 [(270,17601),(620,168),(752,3107),(996,3005),(3780,25232),(3968,2110)])),(4344,(rk true 0 true 117887 true 20098 [(146,40156),(270,65981),(2374,4217),(3520,13880),(3580,35277),(3780,6565)])),(4352,(rk true 0 true 263775 true 67356 [(198,35061),(270,169935),(908,24741),(944,4672),(3688,37440),(4332,93735)])),(4362,(rk true 0 true 103053 true 69694 [(2,83236),(340,12067),(566,7815),(766,21888),(1850,26809),(4332,71137)])),(4364,(rk true 0 true 39520 true 45581 [(146,11997),(538,21378),(752,33880),(908,39151),(4332,13246),(4352,4416)]))]
private def r_1076 : List (List (Nat × RidgeCert)) := [r_1076_c0]
private def r_1077 : List (List (Nat × RidgeCert)) := []
private def r_1078_c0 : List (Nat × RidgeCert) := [(4358,(rk true 0 true 52251 true 12064 [(186,24905),(532,19283),(978,1768),(3288,26647),(3894,1274),(4238,2863)]))]
private def r_1078 : List (List (Nat × RidgeCert)) := [r_1078_c0]
private def r_1079_c0 : List (Nat × RidgeCert) := [(4332,rg),(4344,(rk true 0 true 226344 true 30552 [(306,86508),(538,35472),(868,69084),(944,26213),(3580,36240),(3780,19644)])),(4352,(rk true 0 true 100346 true 35484 [(198,11220),(254,12820),(538,5704),(944,33960),(3456,71453),(4344,7431)])),(4362,(rk true 0 true 1 true 1 [(868,1),(3366,1)])),(4364,(rk true 0 true 5520 true 1280 [(238,308),(306,2784),(752,576),(908,992),(944,889),(3456,1488)]))]
private def r_1079 : List (List (Nat × RidgeCert)) := [r_1079_c0]
private def r_1080_c0 : List (Nat × RidgeCert) := [(4325,(rk false 977548 true 869028 true 862775 [(973,48009),(4105,1108761),(4117,1643348)])),(4337,(rf false 924 false 3059 [(2,4170),(400,149),(973,1756),(1034,74),(1239,2856),(1432,33),(2366,2812),(4122,38)]))]
private def r_1080 : List (List (Nat × RidgeCert)) := [r_1080_c0]
private def r_1081_c0 : List (Nat × RidgeCert) := [(4336,(rk false 4909 true 4925 true 9223 [(756,2082),(1238,1944),(3644,5379),(4104,5039),(4164,2533),(4300,2181)]))]
private def r_1081 : List (List (Nat × RidgeCert)) := [r_1081_c0]
private def r_1082 : List (List (Nat × RidgeCert)) := []
private def r_1083_c0 : List (Nat × RidgeCert) := [(4344,rg),(4352,rg),(4362,(rk true 0 true 1 true 1 [(868,1),(2424,1)])),(4364,rg)]
private def r_1083 : List (List (Nat × RidgeCert)) := [r_1083_c0]
private def r_1084 : List (List (Nat × RidgeCert)) := []
private def r_1085_c0 : List (Nat × RidgeCert) := [(4348,rg),(4368,(rk true 0 true 66129 true 66817 [(9,35719),(134,48771),(283,24424),(916,58859),(2654,53100),(3552,52357)]))]
private def r_1085 : List (List (Nat × RidgeCert)) := [r_1085_c0]
private def r_1086_c0 : List (Nat × RidgeCert) := [(4352,rg),(4362,rg),(4364,rg)]
private def r_1086 : List (List (Nat × RidgeCert)) := [r_1086_c0]
private def r_1087_c0 : List (Nat × RidgeCert) := [(4368,(rk true 0 true 286376 true 227280 [(9,292616),(190,232033),(283,188475),(916,256307),(969,25017),(4296,88024)]))]
private def r_1087 : List (List (Nat × RidgeCert)) := [r_1087_c0]
private def r_1088_c0 : List (Nat × RidgeCert) := [(4362,rg),(4364,rg)]
private def r_1088 : List (List (Nat × RidgeCert)) := [r_1088_c0]
private def r_1089 : List (List (Nat × RidgeCert)) := []
private def r_1090_c0 : List (Nat × RidgeCert) := [(4366,rg)]
private def r_1090 : List (List (Nat × RidgeCert)) := [r_1090_c0]
private def r_1091 : List (List (Nat × RidgeCert)) := []
private def r_1092 : List (List (Nat × RidgeCert)) := []

def ridgesShard47 : List (Nat × List (List (Nat × RidgeCert))) := [
  (1063,r_1063),
  (1064,r_1064),
  (1065,r_1065),
  (1066,r_1066),
  (1067,r_1067),
  (1068,r_1068),
  (1069,r_1069),
  (1070,r_1070),
  (1071,r_1071),
  (1072,r_1072),
  (1073,r_1073),
  (1074,r_1074),
  (1075,r_1075),
  (1076,r_1076),
  (1077,r_1077),
  (1078,r_1078),
  (1079,r_1079),
  (1080,r_1080),
  (1081,r_1081),
  (1082,r_1082),
  (1083,r_1083),
  (1084,r_1084),
  (1085,r_1085),
  (1086,r_1086),
  (1087,r_1087),
  (1088,r_1088),
  (1089,r_1089),
  (1090,r_1090),
  (1091,r_1091),
  (1092,r_1092)
]

set_option maxRecDepth 4000 in
theorem ridgesShard47_ok : checkRidgesSIMD p_SVec fp_SVec rTree rfTree normTree genuineAdjTree ridgesShard47 = true := by decide +kernel
theorem ridgesShard47_keys : ridgesShard47.map Prod.fst = List.range' 1063 30 := by decide +kernel
end HGM.Lorentzian.PoincareCertificates
