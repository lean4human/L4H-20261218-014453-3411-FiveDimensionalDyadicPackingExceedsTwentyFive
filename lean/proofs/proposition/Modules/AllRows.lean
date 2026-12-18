import Rows0
import Rows1
import Rows2
import Rows3
import Rows4
import Rows5
import Rows6
import Rows7
import Rows8
import Rows9
import Rows10
import Rows11
import Rows12
import Rows13
import Rows14
import Rows15
import Rows16
import Rows17
import Rows18
import Rows19
import Rows20
import Rows21
import Rows22
import Rows23
import Rows24
import Rows25
import Rows26
import Rows27
import Rows28
import Rows29
import Rows30
import Rows31
import Rows32
import Rows33
import Rows34
import Rows35
import Rows36
import Rows37
import Rows38
import Rows39
import Rows40
import Rows41
import Rows42
import Rows43
import Rows44
import Rows45
import Rows46
import Rows47
import Rows48
import Rows49

theorem Packing.allRowsChecked (i : ℕ) (hi : i < 300) : Packing.checkRow i = true := by
  by_cases h0 : i < 6
  · exact Packing.rows_0 i (by omega) h0
  by_cases h6 : i < 12
  · exact Packing.rows_1 i (by omega) h6
  by_cases h12 : i < 18
  · exact Packing.rows_2 i (by omega) h12
  by_cases h18 : i < 24
  · exact Packing.rows_3 i (by omega) h18
  by_cases h24 : i < 30
  · exact Packing.rows_4 i (by omega) h24
  by_cases h30 : i < 36
  · exact Packing.rows_5 i (by omega) h30
  by_cases h36 : i < 42
  · exact Packing.rows_6 i (by omega) h36
  by_cases h42 : i < 48
  · exact Packing.rows_7 i (by omega) h42
  by_cases h48 : i < 54
  · exact Packing.rows_8 i (by omega) h48
  by_cases h54 : i < 60
  · exact Packing.rows_9 i (by omega) h54
  by_cases h60 : i < 66
  · exact Packing.rows_10 i (by omega) h60
  by_cases h66 : i < 72
  · exact Packing.rows_11 i (by omega) h66
  by_cases h72 : i < 78
  · exact Packing.rows_12 i (by omega) h72
  by_cases h78 : i < 84
  · exact Packing.rows_13 i (by omega) h78
  by_cases h84 : i < 90
  · exact Packing.rows_14 i (by omega) h84
  by_cases h90 : i < 96
  · exact Packing.rows_15 i (by omega) h90
  by_cases h96 : i < 102
  · exact Packing.rows_16 i (by omega) h96
  by_cases h102 : i < 108
  · exact Packing.rows_17 i (by omega) h102
  by_cases h108 : i < 114
  · exact Packing.rows_18 i (by omega) h108
  by_cases h114 : i < 120
  · exact Packing.rows_19 i (by omega) h114
  by_cases h120 : i < 126
  · exact Packing.rows_20 i (by omega) h120
  by_cases h126 : i < 132
  · exact Packing.rows_21 i (by omega) h126
  by_cases h132 : i < 138
  · exact Packing.rows_22 i (by omega) h132
  by_cases h138 : i < 144
  · exact Packing.rows_23 i (by omega) h138
  by_cases h144 : i < 150
  · exact Packing.rows_24 i (by omega) h144
  by_cases h150 : i < 156
  · exact Packing.rows_25 i (by omega) h150
  by_cases h156 : i < 162
  · exact Packing.rows_26 i (by omega) h156
  by_cases h162 : i < 168
  · exact Packing.rows_27 i (by omega) h162
  by_cases h168 : i < 174
  · exact Packing.rows_28 i (by omega) h168
  by_cases h174 : i < 180
  · exact Packing.rows_29 i (by omega) h174
  by_cases h180 : i < 186
  · exact Packing.rows_30 i (by omega) h180
  by_cases h186 : i < 192
  · exact Packing.rows_31 i (by omega) h186
  by_cases h192 : i < 198
  · exact Packing.rows_32 i (by omega) h192
  by_cases h198 : i < 204
  · exact Packing.rows_33 i (by omega) h198
  by_cases h204 : i < 210
  · exact Packing.rows_34 i (by omega) h204
  by_cases h210 : i < 216
  · exact Packing.rows_35 i (by omega) h210
  by_cases h216 : i < 222
  · exact Packing.rows_36 i (by omega) h216
  by_cases h222 : i < 228
  · exact Packing.rows_37 i (by omega) h222
  by_cases h228 : i < 234
  · exact Packing.rows_38 i (by omega) h228
  by_cases h234 : i < 240
  · exact Packing.rows_39 i (by omega) h234
  by_cases h240 : i < 246
  · exact Packing.rows_40 i (by omega) h240
  by_cases h246 : i < 252
  · exact Packing.rows_41 i (by omega) h246
  by_cases h252 : i < 258
  · exact Packing.rows_42 i (by omega) h252
  by_cases h258 : i < 264
  · exact Packing.rows_43 i (by omega) h258
  by_cases h264 : i < 270
  · exact Packing.rows_44 i (by omega) h264
  by_cases h270 : i < 276
  · exact Packing.rows_45 i (by omega) h270
  by_cases h276 : i < 282
  · exact Packing.rows_46 i (by omega) h276
  by_cases h282 : i < 288
  · exact Packing.rows_47 i (by omega) h282
  by_cases h288 : i < 294
  · exact Packing.rows_48 i (by omega) h288
  exact Packing.rows_49 i (by omega) hi
