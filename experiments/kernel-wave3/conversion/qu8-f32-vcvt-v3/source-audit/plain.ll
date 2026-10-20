; ModuleID = 'unit.c'
source_filename = "unit.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.uint8x8_t = type { [8 x i8] }
%struct.int16x8_t = type { [8 x i16] }
%struct.int16x4_t = type { [4 x i16] }
%struct.float32x2_t = type { [2 x float] }
%struct.float32x4_t = type { [4 x float] }
%struct.uint16x8_t = type { [8 x i16] }
%struct.int32x4_t = type { [4 x i32] }
%struct.vuint8m2_t = type { [32 x i8] }
%struct.vuint16m4_t = type { [32 x i16] }
%struct.vfloat32m8_t = type { [32 x float] }
%struct.vint32m8_t = type { [32 x i32] }
%struct.vint16m4_t = type { [32 x i16] }
%struct.xnn_qu8_f32_cvt_params = type { %struct.anon }
%struct.anon = type { i32, float }

@.str = private unnamed_addr constant [11 x i8] c"batch != 0\00", align 1
@.str.1 = private unnamed_addr constant [9 x i8] c"./neon.c\00", align 1
@__PRETTY_FUNCTION__.test_neon = private unnamed_addr constant [96 x i8] c"void test_neon(size_t, const uint8_t *, float *, const struct xnn_qu8_f32_cvt_params *restrict)\00", align 1
@.str.2 = private unnamed_addr constant [29 x i8] c"batch % sizeof(uint8_t) == 0\00", align 1
@.str.3 = private unnamed_addr constant [14 x i8] c"input != NULL\00", align 1
@.str.4 = private unnamed_addr constant [15 x i8] c"output != NULL\00", align 1
@.str.5 = private unnamed_addr constant [29 x i8] c"batch >= 1 * sizeof(uint8_t)\00", align 1
@.str.6 = private unnamed_addr constant [29 x i8] c"batch <= 7 * sizeof(uint8_t)\00", align 1
@.str.7 = private unnamed_addr constant [8 x i8] c"./rvv.c\00", align 1
@__PRETTY_FUNCTION__.test_rvv = private unnamed_addr constant [95 x i8] c"void test_rvv(size_t, const uint8_t *, float *, const struct xnn_qu8_f32_cvt_params *restrict)\00", align 1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @vld1_u8(i8* noundef %0) #0 {
  %2 = alloca %struct.uint8x8_t, align 1
  %3 = alloca i8*, align 8
  %4 = alloca i64, align 8
  store i8* %0, i8** %3, align 8
  %5 = bitcast %struct.uint8x8_t* %2 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 1 %5, i8 0, i64 8, i1 false)
  store i64 0, i64* %4, align 8
  br label %6

6:                                                ; preds = %17, %1
  %7 = load i64, i64* %4, align 8
  %8 = icmp ult i64 %7, 8
  br i1 %8, label %9, label %20

9:                                                ; preds = %6
  %10 = load i8*, i8** %3, align 8
  %11 = load i64, i64* %4, align 8
  %12 = getelementptr inbounds i8, i8* %10, i64 %11
  %13 = load i8, i8* %12, align 1
  %14 = getelementptr inbounds %struct.uint8x8_t, %struct.uint8x8_t* %2, i32 0, i32 0
  %15 = load i64, i64* %4, align 8
  %16 = getelementptr inbounds [8 x i8], [8 x i8]* %14, i64 0, i64 %15
  store i8 %13, i8* %16, align 1
  br label %17

17:                                               ; preds = %9
  %18 = load i64, i64* %4, align 8
  %19 = add i64 %18, 1
  store i64 %19, i64* %4, align 8
  br label %6, !llvm.loop !5

20:                                               ; preds = %6
  %21 = getelementptr inbounds %struct.uint8x8_t, %struct.uint8x8_t* %2, i32 0, i32 0
  %22 = bitcast [8 x i8]* %21 to i64*
  %23 = load i64, i64* %22, align 1
  ret i64 %23
}

; Function Attrs: argmemonly nofree nounwind willreturn writeonly
declare void @llvm.memset.p0i8.i64(i8* nocapture writeonly, i8, i64, i1 immarg) #1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @vdupq_n_s16(i16 noundef signext %0) #0 {
  %2 = alloca %struct.int16x8_t, align 2
  %3 = alloca i16, align 2
  %4 = alloca i64, align 8
  store i16 %0, i16* %3, align 2
  %5 = bitcast %struct.int16x8_t* %2 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %5, i8 0, i64 16, i1 false)
  store i64 0, i64* %4, align 8
  br label %6

6:                                                ; preds = %14, %1
  %7 = load i64, i64* %4, align 8
  %8 = icmp ult i64 %7, 8
  br i1 %8, label %9, label %17

9:                                                ; preds = %6
  %10 = load i16, i16* %3, align 2
  %11 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %2, i32 0, i32 0
  %12 = load i64, i64* %4, align 8
  %13 = getelementptr inbounds [8 x i16], [8 x i16]* %11, i64 0, i64 %12
  store i16 %10, i16* %13, align 2
  br label %14

14:                                               ; preds = %9
  %15 = load i64, i64* %4, align 8
  %16 = add i64 %15, 1
  store i64 %16, i64* %4, align 8
  br label %6, !llvm.loop !7

17:                                               ; preds = %6
  %18 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %2, i32 0, i32 0
  %19 = bitcast [8 x i16]* %18 to { i64, i64 }*
  %20 = load { i64, i64 }, { i64, i64 }* %19, align 2
  ret { i64, i64 } %20
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @vget_low_s16(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.int16x4_t, align 2
  %4 = alloca %struct.int16x8_t, align 2
  %5 = alloca i64, align 8
  %6 = bitcast %struct.int16x8_t* %4 to { i64, i64 }*
  %7 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 0
  store i64 %0, i64* %7, align 2
  %8 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 1
  store i64 %1, i64* %8, align 2
  %9 = bitcast %struct.int16x4_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %9, i8 0, i64 8, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %21, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 4
  br i1 %12, label %13, label %24

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = getelementptr inbounds [8 x i16], [8 x i16]* %14, i64 0, i64 %15
  %17 = load i16, i16* %16, align 2
  %18 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %19 = load i64, i64* %5, align 8
  %20 = getelementptr inbounds [4 x i16], [4 x i16]* %18, i64 0, i64 %19
  store i16 %17, i16* %20, align 2
  br label %21

21:                                               ; preds = %13
  %22 = load i64, i64* %5, align 8
  %23 = add i64 %22, 1
  store i64 %23, i64* %5, align 8
  br label %10, !llvm.loop !8

24:                                               ; preds = %10
  %25 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %26 = bitcast [4 x i16]* %25 to i64*
  %27 = load i64, i64* %26, align 2
  ret i64 %27
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @vget_high_s16(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.int16x4_t, align 2
  %4 = alloca %struct.int16x8_t, align 2
  %5 = alloca i64, align 8
  %6 = bitcast %struct.int16x8_t* %4 to { i64, i64 }*
  %7 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 0
  store i64 %0, i64* %7, align 2
  %8 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 1
  store i64 %1, i64* %8, align 2
  %9 = bitcast %struct.int16x4_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %9, i8 0, i64 8, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %22, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 4
  br i1 %12, label %13, label %25

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = add i64 %15, 4
  %17 = getelementptr inbounds [8 x i16], [8 x i16]* %14, i64 0, i64 %16
  %18 = load i16, i16* %17, align 2
  %19 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %20 = load i64, i64* %5, align 8
  %21 = getelementptr inbounds [4 x i16], [4 x i16]* %19, i64 0, i64 %20
  store i16 %18, i16* %21, align 2
  br label %22

22:                                               ; preds = %13
  %23 = load i64, i64* %5, align 8
  %24 = add i64 %23, 1
  store i64 %24, i64* %5, align 8
  br label %10, !llvm.loop !9

25:                                               ; preds = %10
  %26 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %27 = bitcast [4 x i16]* %26 to i64*
  %28 = load i64, i64* %27, align 2
  ret i64 %28
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @vst1_f32(float* noundef %0, <2 x float> %1) #2 {
  %3 = alloca %struct.float32x2_t, align 4
  %4 = alloca float*, align 8
  %5 = alloca i64, align 8
  %6 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %7 = bitcast [2 x float]* %6 to <2 x float>*
  store <2 x float> %1, <2 x float>* %7, align 4
  store float* %0, float** %4, align 8
  store i64 0, i64* %5, align 8
  br label %8

8:                                                ; preds = %19, %2
  %9 = load i64, i64* %5, align 8
  %10 = icmp ult i64 %9, 2
  br i1 %10, label %11, label %22

11:                                               ; preds = %8
  %12 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %13 = load i64, i64* %5, align 8
  %14 = getelementptr inbounds [2 x float], [2 x float]* %12, i64 0, i64 %13
  %15 = load float, float* %14, align 4
  %16 = load float*, float** %4, align 8
  %17 = load i64, i64* %5, align 8
  %18 = getelementptr inbounds float, float* %16, i64 %17
  store float %15, float* %18, align 4
  br label %19

19:                                               ; preds = %11
  %20 = load i64, i64* %5, align 8
  %21 = add i64 %20, 1
  store i64 %21, i64* %5, align 8
  br label %8, !llvm.loop !10

22:                                               ; preds = %8
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @vst1_lane_f32(float* noundef %0, <2 x float> %1, i32 noundef %2) #2 {
  %4 = alloca %struct.float32x2_t, align 4
  %5 = alloca float*, align 8
  %6 = alloca i32, align 4
  %7 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %4, i32 0, i32 0
  %8 = bitcast [2 x float]* %7 to <2 x float>*
  store <2 x float> %1, <2 x float>* %8, align 4
  store float* %0, float** %5, align 8
  store i32 %2, i32* %6, align 4
  %9 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %4, i32 0, i32 0
  %10 = load i32, i32* %6, align 4
  %11 = sext i32 %10 to i64
  %12 = getelementptr inbounds [2 x float], [2 x float]* %9, i64 0, i64 %11
  %13 = load float, float* %12, align 4
  %14 = load float*, float** %5, align 8
  store float %13, float* %14, align 4
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { <2 x float>, <2 x float> } @vdupq_n_f32(float noundef %0) #0 {
  %2 = alloca %struct.float32x4_t, align 4
  %3 = alloca float, align 4
  %4 = alloca i64, align 8
  store float %0, float* %3, align 4
  %5 = bitcast %struct.float32x4_t* %2 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %5, i8 0, i64 16, i1 false)
  store i64 0, i64* %4, align 8
  br label %6

6:                                                ; preds = %14, %1
  %7 = load i64, i64* %4, align 8
  %8 = icmp ult i64 %7, 4
  br i1 %8, label %9, label %17

9:                                                ; preds = %6
  %10 = load float, float* %3, align 4
  %11 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %2, i32 0, i32 0
  %12 = load i64, i64* %4, align 8
  %13 = getelementptr inbounds [4 x float], [4 x float]* %11, i64 0, i64 %12
  store float %10, float* %13, align 4
  br label %14

14:                                               ; preds = %9
  %15 = load i64, i64* %4, align 8
  %16 = add i64 %15, 1
  store i64 %16, i64* %4, align 8
  br label %6, !llvm.loop !11

17:                                               ; preds = %6
  %18 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %2, i32 0, i32 0
  %19 = bitcast [4 x float]* %18 to { <2 x float>, <2 x float> }*
  %20 = load { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %19, align 4
  ret { <2 x float>, <2 x float> } %20
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @vst1q_f32(float* noundef %0, <2 x float> %1, <2 x float> %2) #2 {
  %4 = alloca %struct.float32x4_t, align 4
  %5 = alloca float*, align 8
  %6 = alloca i64, align 8
  %7 = bitcast %struct.float32x4_t* %4 to { <2 x float>, <2 x float> }*
  %8 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %7, i32 0, i32 0
  store <2 x float> %1, <2 x float>* %8, align 4
  %9 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %7, i32 0, i32 1
  store <2 x float> %2, <2 x float>* %9, align 4
  store float* %0, float** %5, align 8
  store i64 0, i64* %6, align 8
  br label %10

10:                                               ; preds = %21, %3
  %11 = load i64, i64* %6, align 8
  %12 = icmp ult i64 %11, 4
  br i1 %12, label %13, label %24

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %4, i32 0, i32 0
  %15 = load i64, i64* %6, align 8
  %16 = getelementptr inbounds [4 x float], [4 x float]* %14, i64 0, i64 %15
  %17 = load float, float* %16, align 4
  %18 = load float*, float** %5, align 8
  %19 = load i64, i64* %6, align 8
  %20 = getelementptr inbounds float, float* %18, i64 %19
  store float %17, float* %20, align 4
  br label %21

21:                                               ; preds = %13
  %22 = load i64, i64* %6, align 8
  %23 = add i64 %22, 1
  store i64 %23, i64* %6, align 8
  br label %10, !llvm.loop !12

24:                                               ; preds = %10
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %0, <2 x float> %1, <2 x float> %2, <2 x float> %3) #2 {
  %5 = alloca %struct.float32x4_t, align 4
  %6 = alloca %struct.float32x4_t, align 4
  %7 = alloca %struct.float32x4_t, align 4
  %8 = alloca i64, align 8
  %9 = bitcast %struct.float32x4_t* %6 to { <2 x float>, <2 x float> }*
  %10 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %9, i32 0, i32 0
  store <2 x float> %0, <2 x float>* %10, align 4
  %11 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %9, i32 0, i32 1
  store <2 x float> %1, <2 x float>* %11, align 4
  %12 = bitcast %struct.float32x4_t* %7 to { <2 x float>, <2 x float> }*
  %13 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %12, i32 0, i32 0
  store <2 x float> %2, <2 x float>* %13, align 4
  %14 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %12, i32 0, i32 1
  store <2 x float> %3, <2 x float>* %14, align 4
  %15 = bitcast %struct.float32x4_t* %5 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %15, i8 0, i64 16, i1 false)
  store i64 0, i64* %8, align 8
  br label %16

16:                                               ; preds = %32, %4
  %17 = load i64, i64* %8, align 8
  %18 = icmp ult i64 %17, 4
  br i1 %18, label %19, label %35

19:                                               ; preds = %16
  %20 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %6, i32 0, i32 0
  %21 = load i64, i64* %8, align 8
  %22 = getelementptr inbounds [4 x float], [4 x float]* %20, i64 0, i64 %21
  %23 = load float, float* %22, align 4
  %24 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %7, i32 0, i32 0
  %25 = load i64, i64* %8, align 8
  %26 = getelementptr inbounds [4 x float], [4 x float]* %24, i64 0, i64 %25
  %27 = load float, float* %26, align 4
  %28 = fmul float %23, %27
  %29 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %5, i32 0, i32 0
  %30 = load i64, i64* %8, align 8
  %31 = getelementptr inbounds [4 x float], [4 x float]* %29, i64 0, i64 %30
  store float %28, float* %31, align 4
  br label %32

32:                                               ; preds = %19
  %33 = load i64, i64* %8, align 8
  %34 = add i64 %33, 1
  store i64 %34, i64* %8, align 8
  br label %16, !llvm.loop !13

35:                                               ; preds = %16
  %36 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %5, i32 0, i32 0
  %37 = bitcast [4 x float]* %36 to { <2 x float>, <2 x float> }*
  %38 = load { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %37, align 4
  ret { <2 x float>, <2 x float> } %38
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local <2 x float> @vget_low_f32(<2 x float> %0, <2 x float> %1) #2 {
  %3 = alloca %struct.float32x2_t, align 4
  %4 = alloca %struct.float32x4_t, align 4
  %5 = alloca i64, align 8
  %6 = bitcast %struct.float32x4_t* %4 to { <2 x float>, <2 x float> }*
  %7 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %6, i32 0, i32 0
  store <2 x float> %0, <2 x float>* %7, align 4
  %8 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %6, i32 0, i32 1
  store <2 x float> %1, <2 x float>* %8, align 4
  %9 = bitcast %struct.float32x2_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %9, i8 0, i64 8, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %21, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 2
  br i1 %12, label %13, label %24

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = getelementptr inbounds [4 x float], [4 x float]* %14, i64 0, i64 %15
  %17 = load float, float* %16, align 4
  %18 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %19 = load i64, i64* %5, align 8
  %20 = getelementptr inbounds [2 x float], [2 x float]* %18, i64 0, i64 %19
  store float %17, float* %20, align 4
  br label %21

21:                                               ; preds = %13
  %22 = load i64, i64* %5, align 8
  %23 = add i64 %22, 1
  store i64 %23, i64* %5, align 8
  br label %10, !llvm.loop !14

24:                                               ; preds = %10
  %25 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %26 = bitcast [2 x float]* %25 to <2 x float>*
  %27 = load <2 x float>, <2 x float>* %26, align 4
  ret <2 x float> %27
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local <2 x float> @vget_high_f32(<2 x float> %0, <2 x float> %1) #2 {
  %3 = alloca %struct.float32x2_t, align 4
  %4 = alloca %struct.float32x4_t, align 4
  %5 = alloca i64, align 8
  %6 = bitcast %struct.float32x4_t* %4 to { <2 x float>, <2 x float> }*
  %7 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %6, i32 0, i32 0
  store <2 x float> %0, <2 x float>* %7, align 4
  %8 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %6, i32 0, i32 1
  store <2 x float> %1, <2 x float>* %8, align 4
  %9 = bitcast %struct.float32x2_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %9, i8 0, i64 8, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %22, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 2
  br i1 %12, label %13, label %25

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = add i64 %15, 2
  %17 = getelementptr inbounds [4 x float], [4 x float]* %14, i64 0, i64 %16
  %18 = load float, float* %17, align 4
  %19 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %20 = load i64, i64* %5, align 8
  %21 = getelementptr inbounds [2 x float], [2 x float]* %19, i64 0, i64 %20
  store float %18, float* %21, align 4
  br label %22

22:                                               ; preds = %13
  %23 = load i64, i64* %5, align 8
  %24 = add i64 %23, 1
  store i64 %24, i64* %5, align 8
  br label %10, !llvm.loop !15

25:                                               ; preds = %10
  %26 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %3, i32 0, i32 0
  %27 = bitcast [2 x float]* %26 to <2 x float>*
  %28 = load <2 x float>, <2 x float>* %27, align 4
  ret <2 x float> %28
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @vreinterpretq_s16_u16(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.int16x8_t, align 2
  %4 = alloca %struct.uint16x8_t, align 2
  %5 = alloca i64, align 8
  %6 = bitcast %struct.uint16x8_t* %4 to { i64, i64 }*
  %7 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 0
  store i64 %0, i64* %7, align 2
  %8 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 1
  store i64 %1, i64* %8, align 2
  store i64 0, i64* %5, align 8
  br label %9

9:                                                ; preds = %41, %2
  %10 = load i64, i64* %5, align 8
  %11 = icmp ult i64 %10, 8
  br i1 %11, label %12, label %44

12:                                               ; preds = %9
  %13 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %4, i32 0, i32 0
  %14 = load i64, i64* %5, align 8
  %15 = getelementptr inbounds [8 x i16], [8 x i16]* %13, i64 0, i64 %14
  %16 = load i16, i16* %15, align 2
  %17 = zext i16 %16 to i32
  %18 = icmp sle i32 %17, 32767
  br i1 %18, label %19, label %25

19:                                               ; preds = %12
  %20 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %4, i32 0, i32 0
  %21 = load i64, i64* %5, align 8
  %22 = getelementptr inbounds [8 x i16], [8 x i16]* %20, i64 0, i64 %21
  %23 = load i16, i16* %22, align 2
  %24 = sext i16 %23 to i32
  br label %35

25:                                               ; preds = %12
  %26 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %4, i32 0, i32 0
  %27 = load i64, i64* %5, align 8
  %28 = getelementptr inbounds [8 x i16], [8 x i16]* %26, i64 0, i64 %27
  %29 = load i16, i16* %28, align 2
  %30 = zext i16 %29 to i32
  %31 = sub nsw i32 65535, %30
  %32 = sub nsw i32 -1, %31
  %33 = trunc i32 %32 to i16
  %34 = sext i16 %33 to i32
  br label %35

35:                                               ; preds = %25, %19
  %36 = phi i32 [ %24, %19 ], [ %34, %25 ]
  %37 = trunc i32 %36 to i16
  %38 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %3, i32 0, i32 0
  %39 = load i64, i64* %5, align 8
  %40 = getelementptr inbounds [8 x i16], [8 x i16]* %38, i64 0, i64 %39
  store i16 %37, i16* %40, align 2
  br label %41

41:                                               ; preds = %35
  %42 = load i64, i64* %5, align 8
  %43 = add i64 %42, 1
  store i64 %43, i64* %5, align 8
  br label %9, !llvm.loop !16

44:                                               ; preds = %9
  %45 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %3, i32 0, i32 0
  %46 = bitcast [8 x i16]* %45 to { i64, i64 }*
  %47 = load { i64, i64 }, { i64, i64 }* %46, align 2
  ret { i64, i64 } %47
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @vreinterpretq_u16_s16(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.uint16x8_t, align 2
  %4 = alloca %struct.int16x8_t, align 2
  %5 = alloca i64, align 8
  %6 = bitcast %struct.int16x8_t* %4 to { i64, i64 }*
  %7 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 0
  store i64 %0, i64* %7, align 2
  %8 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 1
  store i64 %1, i64* %8, align 2
  store i64 0, i64* %5, align 8
  br label %9

9:                                                ; preds = %20, %2
  %10 = load i64, i64* %5, align 8
  %11 = icmp ult i64 %10, 8
  br i1 %11, label %12, label %23

12:                                               ; preds = %9
  %13 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %4, i32 0, i32 0
  %14 = load i64, i64* %5, align 8
  %15 = getelementptr inbounds [8 x i16], [8 x i16]* %13, i64 0, i64 %14
  %16 = load i16, i16* %15, align 2
  %17 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %3, i32 0, i32 0
  %18 = load i64, i64* %5, align 8
  %19 = getelementptr inbounds [8 x i16], [8 x i16]* %17, i64 0, i64 %18
  store i16 %16, i16* %19, align 2
  br label %20

20:                                               ; preds = %12
  %21 = load i64, i64* %5, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %5, align 8
  br label %9, !llvm.loop !17

23:                                               ; preds = %9
  %24 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %3, i32 0, i32 0
  %25 = bitcast [8 x i16]* %24 to { i64, i64 }*
  %26 = load { i64, i64 }, { i64, i64 }* %25, align 2
  ret { i64, i64 } %26
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @vmovl_s16(i64 %0) #0 {
  %2 = alloca %struct.int32x4_t, align 4
  %3 = alloca %struct.int16x4_t, align 2
  %4 = alloca i64, align 8
  %5 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %6 = bitcast [4 x i16]* %5 to i64*
  store i64 %0, i64* %6, align 2
  %7 = bitcast %struct.int32x4_t* %2 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %7, i8 0, i64 16, i1 false)
  store i64 0, i64* %4, align 8
  br label %8

8:                                                ; preds = %20, %1
  %9 = load i64, i64* %4, align 8
  %10 = icmp ult i64 %9, 4
  br i1 %10, label %11, label %23

11:                                               ; preds = %8
  %12 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %3, i32 0, i32 0
  %13 = load i64, i64* %4, align 8
  %14 = getelementptr inbounds [4 x i16], [4 x i16]* %12, i64 0, i64 %13
  %15 = load i16, i16* %14, align 2
  %16 = sext i16 %15 to i32
  %17 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %2, i32 0, i32 0
  %18 = load i64, i64* %4, align 8
  %19 = getelementptr inbounds [4 x i32], [4 x i32]* %17, i64 0, i64 %18
  store i32 %16, i32* %19, align 4
  br label %20

20:                                               ; preds = %11
  %21 = load i64, i64* %4, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %4, align 8
  br label %8, !llvm.loop !18

23:                                               ; preds = %8
  %24 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %2, i32 0, i32 0
  %25 = bitcast [4 x i32]* %24 to { i64, i64 }*
  %26 = load { i64, i64 }, { i64, i64 }* %25, align 4
  ret { i64, i64 } %26
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @vaddw_u8(i64 %0, i64 %1, i64 %2) #0 {
  %4 = alloca %struct.uint16x8_t, align 2
  %5 = alloca %struct.uint16x8_t, align 2
  %6 = alloca %struct.uint8x8_t, align 1
  %7 = alloca i64, align 8
  %8 = bitcast %struct.uint16x8_t* %5 to { i64, i64 }*
  %9 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %8, i32 0, i32 0
  store i64 %0, i64* %9, align 2
  %10 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %8, i32 0, i32 1
  store i64 %1, i64* %10, align 2
  %11 = getelementptr inbounds %struct.uint8x8_t, %struct.uint8x8_t* %6, i32 0, i32 0
  %12 = bitcast [8 x i8]* %11 to i64*
  store i64 %2, i64* %12, align 1
  %13 = bitcast %struct.uint16x8_t* %4 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %13, i8 0, i64 16, i1 false)
  store i64 0, i64* %7, align 8
  br label %14

14:                                               ; preds = %33, %3
  %15 = load i64, i64* %7, align 8
  %16 = icmp ult i64 %15, 8
  br i1 %16, label %17, label %36

17:                                               ; preds = %14
  %18 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %5, i32 0, i32 0
  %19 = load i64, i64* %7, align 8
  %20 = getelementptr inbounds [8 x i16], [8 x i16]* %18, i64 0, i64 %19
  %21 = load i16, i16* %20, align 2
  %22 = zext i16 %21 to i64
  %23 = getelementptr inbounds %struct.uint8x8_t, %struct.uint8x8_t* %6, i32 0, i32 0
  %24 = load i64, i64* %7, align 8
  %25 = getelementptr inbounds [8 x i8], [8 x i8]* %23, i64 0, i64 %24
  %26 = load i8, i8* %25, align 1
  %27 = zext i8 %26 to i64
  %28 = add nsw i64 %22, %27
  %29 = trunc i64 %28 to i16
  %30 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %4, i32 0, i32 0
  %31 = load i64, i64* %7, align 8
  %32 = getelementptr inbounds [8 x i16], [8 x i16]* %30, i64 0, i64 %31
  store i16 %29, i16* %32, align 2
  br label %33

33:                                               ; preds = %17
  %34 = load i64, i64* %7, align 8
  %35 = add i64 %34, 1
  store i64 %35, i64* %7, align 8
  br label %14, !llvm.loop !19

36:                                               ; preds = %14
  %37 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %4, i32 0, i32 0
  %38 = bitcast [8 x i16]* %37 to { i64, i64 }*
  %39 = load { i64, i64 }, { i64, i64 }* %38, align 2
  ret { i64, i64 } %39
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.float32x4_t, align 4
  %4 = alloca %struct.int32x4_t, align 4
  %5 = alloca i64, align 8
  %6 = bitcast %struct.int32x4_t* %4 to { i64, i64 }*
  %7 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 0
  store i64 %0, i64* %7, align 4
  %8 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %6, i32 0, i32 1
  store i64 %1, i64* %8, align 4
  %9 = bitcast %struct.float32x4_t* %3 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %9, i8 0, i64 16, i1 false)
  store i64 0, i64* %5, align 8
  br label %10

10:                                               ; preds = %22, %2
  %11 = load i64, i64* %5, align 8
  %12 = icmp ult i64 %11, 4
  br i1 %12, label %13, label %25

13:                                               ; preds = %10
  %14 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %4, i32 0, i32 0
  %15 = load i64, i64* %5, align 8
  %16 = getelementptr inbounds [4 x i32], [4 x i32]* %14, i64 0, i64 %15
  %17 = load i32, i32* %16, align 4
  %18 = sitofp i32 %17 to float
  %19 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %3, i32 0, i32 0
  %20 = load i64, i64* %5, align 8
  %21 = getelementptr inbounds [4 x float], [4 x float]* %19, i64 0, i64 %20
  store float %18, float* %21, align 4
  br label %22

22:                                               ; preds = %13
  %23 = load i64, i64* %5, align 8
  %24 = add i64 %23, 1
  store i64 %24, i64* %5, align 8
  br label %10, !llvm.loop !20

25:                                               ; preds = %10
  %26 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %3, i32 0, i32 0
  %27 = bitcast [4 x float]* %26 to { <2 x float>, <2 x float> }*
  %28 = load { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %27, align 4
  ret { <2 x float>, <2 x float> } %28
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @__riscv_vsetvl_e8m2(i64 noundef %0) #0 {
  %2 = alloca i64, align 8
  store i64 %0, i64* %2, align 8
  %3 = load i64, i64* %2, align 8
  %4 = icmp ult i64 %3, 32
  br i1 %4, label %5, label %7

5:                                                ; preds = %1
  %6 = load i64, i64* %2, align 8
  br label %8

7:                                                ; preds = %1
  br label %8

8:                                                ; preds = %7, %5
  %9 = phi i64 [ %6, %5 ], [ 32, %7 ]
  ret i64 %9
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vle8_v_u8m2(%struct.vuint8m2_t* noalias sret(%struct.vuint8m2_t) align 1 %0, i8* noundef %1, i64 noundef %2) #0 {
  %4 = alloca i8*, align 8
  %5 = alloca i64, align 8
  %6 = alloca i64, align 8
  store i8* %1, i8** %4, align 8
  store i64 %2, i64* %5, align 8
  %7 = bitcast %struct.vuint8m2_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 1 %7, i8 0, i64 32, i1 false)
  store i64 0, i64* %6, align 8
  br label %8

8:                                                ; preds = %20, %3
  %9 = load i64, i64* %6, align 8
  %10 = load i64, i64* %5, align 8
  %11 = icmp ult i64 %9, %10
  br i1 %11, label %12, label %23

12:                                               ; preds = %8
  %13 = load i8*, i8** %4, align 8
  %14 = load i64, i64* %6, align 8
  %15 = getelementptr inbounds i8, i8* %13, i64 %14
  %16 = load i8, i8* %15, align 1
  %17 = getelementptr inbounds %struct.vuint8m2_t, %struct.vuint8m2_t* %0, i32 0, i32 0
  %18 = load i64, i64* %6, align 8
  %19 = getelementptr inbounds [32 x i8], [32 x i8]* %17, i64 0, i64 %18
  store i8 %16, i8* %19, align 1
  br label %20

20:                                               ; preds = %12
  %21 = load i64, i64* %6, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %6, align 8
  br label %8, !llvm.loop !21

23:                                               ; preds = %8
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vadd_vx_u16m4(%struct.vuint16m4_t* noalias sret(%struct.vuint16m4_t) align 2 %0, %struct.vuint16m4_t* noundef byval(%struct.vuint16m4_t) align 8 %1, i16 noundef zeroext %2, i64 noundef %3) #0 {
  %5 = alloca i16, align 2
  %6 = alloca i64, align 8
  %7 = alloca i64, align 8
  store i16 %2, i16* %5, align 2
  store i64 %3, i64* %6, align 8
  %8 = bitcast %struct.vuint16m4_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %8, i8 0, i64 64, i1 false)
  store i64 0, i64* %7, align 8
  br label %9

9:                                                ; preds = %26, %4
  %10 = load i64, i64* %7, align 8
  %11 = load i64, i64* %6, align 8
  %12 = icmp ult i64 %10, %11
  br i1 %12, label %13, label %29

13:                                               ; preds = %9
  %14 = getelementptr inbounds %struct.vuint16m4_t, %struct.vuint16m4_t* %1, i32 0, i32 0
  %15 = load i64, i64* %7, align 8
  %16 = getelementptr inbounds [32 x i16], [32 x i16]* %14, i64 0, i64 %15
  %17 = load i16, i16* %16, align 2
  %18 = zext i16 %17 to i32
  %19 = load i16, i16* %5, align 2
  %20 = zext i16 %19 to i32
  %21 = add nsw i32 %18, %20
  %22 = trunc i32 %21 to i16
  %23 = getelementptr inbounds %struct.vuint16m4_t, %struct.vuint16m4_t* %0, i32 0, i32 0
  %24 = load i64, i64* %7, align 8
  %25 = getelementptr inbounds [32 x i16], [32 x i16]* %23, i64 0, i64 %24
  store i16 %22, i16* %25, align 2
  br label %26

26:                                               ; preds = %13
  %27 = load i64, i64* %7, align 8
  %28 = add i64 %27, 1
  store i64 %28, i64* %7, align 8
  br label %9, !llvm.loop !22

29:                                               ; preds = %9
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vse32_v_f32m8(float* noundef %0, %struct.vfloat32m8_t* noundef byval(%struct.vfloat32m8_t) align 8 %1, i64 noundef %2) #0 {
  %4 = alloca float*, align 8
  %5 = alloca i64, align 8
  %6 = alloca i64, align 8
  store float* %0, float** %4, align 8
  store i64 %2, i64* %5, align 8
  store i64 0, i64* %6, align 8
  br label %7

7:                                                ; preds = %19, %3
  %8 = load i64, i64* %6, align 8
  %9 = load i64, i64* %5, align 8
  %10 = icmp ult i64 %8, %9
  br i1 %10, label %11, label %22

11:                                               ; preds = %7
  %12 = getelementptr inbounds %struct.vfloat32m8_t, %struct.vfloat32m8_t* %1, i32 0, i32 0
  %13 = load i64, i64* %6, align 8
  %14 = getelementptr inbounds [32 x float], [32 x float]* %12, i64 0, i64 %13
  %15 = load float, float* %14, align 4
  %16 = load float*, float** %4, align 8
  %17 = load i64, i64* %6, align 8
  %18 = getelementptr inbounds float, float* %16, i64 %17
  store float %15, float* %18, align 4
  br label %19

19:                                               ; preds = %11
  %20 = load i64, i64* %6, align 8
  %21 = add i64 %20, 1
  store i64 %21, i64* %6, align 8
  br label %7, !llvm.loop !23

22:                                               ; preds = %7
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vsext_vf2_i32m8(%struct.vint32m8_t* noalias sret(%struct.vint32m8_t) align 4 %0, %struct.vint16m4_t* noundef byval(%struct.vint16m4_t) align 8 %1, i64 noundef %2) #0 {
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  store i64 %2, i64* %4, align 8
  %6 = bitcast %struct.vint32m8_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %6, i8 0, i64 128, i1 false)
  store i64 0, i64* %5, align 8
  br label %7

7:                                                ; preds = %20, %3
  %8 = load i64, i64* %5, align 8
  %9 = load i64, i64* %4, align 8
  %10 = icmp ult i64 %8, %9
  br i1 %10, label %11, label %23

11:                                               ; preds = %7
  %12 = getelementptr inbounds %struct.vint16m4_t, %struct.vint16m4_t* %1, i32 0, i32 0
  %13 = load i64, i64* %5, align 8
  %14 = getelementptr inbounds [32 x i16], [32 x i16]* %12, i64 0, i64 %13
  %15 = load i16, i16* %14, align 2
  %16 = sext i16 %15 to i32
  %17 = getelementptr inbounds %struct.vint32m8_t, %struct.vint32m8_t* %0, i32 0, i32 0
  %18 = load i64, i64* %5, align 8
  %19 = getelementptr inbounds [32 x i32], [32 x i32]* %17, i64 0, i64 %18
  store i32 %16, i32* %19, align 4
  br label %20

20:                                               ; preds = %11
  %21 = load i64, i64* %5, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %5, align 8
  br label %7, !llvm.loop !24

23:                                               ; preds = %7
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vzext_vf2_u16m4(%struct.vuint16m4_t* noalias sret(%struct.vuint16m4_t) align 2 %0, %struct.vuint8m2_t* noundef byval(%struct.vuint8m2_t) align 8 %1, i64 noundef %2) #0 {
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  store i64 %2, i64* %4, align 8
  %6 = bitcast %struct.vuint16m4_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 2 %6, i8 0, i64 64, i1 false)
  store i64 0, i64* %5, align 8
  br label %7

7:                                                ; preds = %20, %3
  %8 = load i64, i64* %5, align 8
  %9 = load i64, i64* %4, align 8
  %10 = icmp ult i64 %8, %9
  br i1 %10, label %11, label %23

11:                                               ; preds = %7
  %12 = getelementptr inbounds %struct.vuint8m2_t, %struct.vuint8m2_t* %1, i32 0, i32 0
  %13 = load i64, i64* %5, align 8
  %14 = getelementptr inbounds [32 x i8], [32 x i8]* %12, i64 0, i64 %13
  %15 = load i8, i8* %14, align 1
  %16 = zext i8 %15 to i16
  %17 = getelementptr inbounds %struct.vuint16m4_t, %struct.vuint16m4_t* %0, i32 0, i32 0
  %18 = load i64, i64* %5, align 8
  %19 = getelementptr inbounds [32 x i16], [32 x i16]* %17, i64 0, i64 %18
  store i16 %16, i16* %19, align 2
  br label %20

20:                                               ; preds = %11
  %21 = load i64, i64* %5, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %5, align 8
  br label %7, !llvm.loop !25

23:                                               ; preds = %7
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vfcvt_f_x_v_f32m8(%struct.vfloat32m8_t* noalias sret(%struct.vfloat32m8_t) align 4 %0, %struct.vint32m8_t* noundef byval(%struct.vint32m8_t) align 8 %1, i64 noundef %2) #0 {
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  store i64 %2, i64* %4, align 8
  %6 = bitcast %struct.vfloat32m8_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %6, i8 0, i64 128, i1 false)
  store i64 0, i64* %5, align 8
  br label %7

7:                                                ; preds = %20, %3
  %8 = load i64, i64* %5, align 8
  %9 = load i64, i64* %4, align 8
  %10 = icmp ult i64 %8, %9
  br i1 %10, label %11, label %23

11:                                               ; preds = %7
  %12 = getelementptr inbounds %struct.vint32m8_t, %struct.vint32m8_t* %1, i32 0, i32 0
  %13 = load i64, i64* %5, align 8
  %14 = getelementptr inbounds [32 x i32], [32 x i32]* %12, i64 0, i64 %13
  %15 = load i32, i32* %14, align 4
  %16 = sitofp i32 %15 to float
  %17 = getelementptr inbounds %struct.vfloat32m8_t, %struct.vfloat32m8_t* %0, i32 0, i32 0
  %18 = load i64, i64* %5, align 8
  %19 = getelementptr inbounds [32 x float], [32 x float]* %17, i64 0, i64 %18
  store float %16, float* %19, align 4
  br label %20

20:                                               ; preds = %11
  %21 = load i64, i64* %5, align 8
  %22 = add i64 %21, 1
  store i64 %22, i64* %5, align 8
  br label %7, !llvm.loop !26

23:                                               ; preds = %7
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vfmul_vf_f32m8(%struct.vfloat32m8_t* noalias sret(%struct.vfloat32m8_t) align 4 %0, %struct.vfloat32m8_t* noundef byval(%struct.vfloat32m8_t) align 8 %1, float noundef %2, i64 noundef %3) #0 {
  %5 = alloca float, align 4
  %6 = alloca i64, align 8
  %7 = alloca i64, align 8
  store float %2, float* %5, align 4
  store i64 %3, i64* %6, align 8
  %8 = bitcast %struct.vfloat32m8_t* %0 to i8*
  call void @llvm.memset.p0i8.i64(i8* align 4 %8, i8 0, i64 128, i1 false)
  store i64 0, i64* %7, align 8
  br label %9

9:                                                ; preds = %23, %4
  %10 = load i64, i64* %7, align 8
  %11 = load i64, i64* %6, align 8
  %12 = icmp ult i64 %10, %11
  br i1 %12, label %13, label %26

13:                                               ; preds = %9
  %14 = getelementptr inbounds %struct.vfloat32m8_t, %struct.vfloat32m8_t* %1, i32 0, i32 0
  %15 = load i64, i64* %7, align 8
  %16 = getelementptr inbounds [32 x float], [32 x float]* %14, i64 0, i64 %15
  %17 = load float, float* %16, align 4
  %18 = load float, float* %5, align 4
  %19 = fmul float %17, %18
  %20 = getelementptr inbounds %struct.vfloat32m8_t, %struct.vfloat32m8_t* %0, i32 0, i32 0
  %21 = load i64, i64* %7, align 8
  %22 = getelementptr inbounds [32 x float], [32 x float]* %20, i64 0, i64 %21
  store float %19, float* %22, align 4
  br label %23

23:                                               ; preds = %13
  %24 = load i64, i64* %7, align 8
  %25 = add i64 %24, 1
  store i64 %25, i64* %7, align 8
  br label %9, !llvm.loop !27

26:                                               ; preds = %9
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @__riscv_vreinterpret_v_u16m4_i16m4(%struct.vint16m4_t* noalias sret(%struct.vint16m4_t) align 2 %0, %struct.vuint16m4_t* noundef byval(%struct.vuint16m4_t) align 8 %1) #0 {
  %3 = alloca i64, align 8
  store i64 0, i64* %3, align 8
  br label %4

4:                                                ; preds = %36, %2
  %5 = load i64, i64* %3, align 8
  %6 = icmp ult i64 %5, 32
  br i1 %6, label %7, label %39

7:                                                ; preds = %4
  %8 = getelementptr inbounds %struct.vuint16m4_t, %struct.vuint16m4_t* %1, i32 0, i32 0
  %9 = load i64, i64* %3, align 8
  %10 = getelementptr inbounds [32 x i16], [32 x i16]* %8, i64 0, i64 %9
  %11 = load i16, i16* %10, align 2
  %12 = zext i16 %11 to i32
  %13 = icmp sle i32 %12, 32767
  br i1 %13, label %14, label %20

14:                                               ; preds = %7
  %15 = getelementptr inbounds %struct.vuint16m4_t, %struct.vuint16m4_t* %1, i32 0, i32 0
  %16 = load i64, i64* %3, align 8
  %17 = getelementptr inbounds [32 x i16], [32 x i16]* %15, i64 0, i64 %16
  %18 = load i16, i16* %17, align 2
  %19 = sext i16 %18 to i32
  br label %30

20:                                               ; preds = %7
  %21 = getelementptr inbounds %struct.vuint16m4_t, %struct.vuint16m4_t* %1, i32 0, i32 0
  %22 = load i64, i64* %3, align 8
  %23 = getelementptr inbounds [32 x i16], [32 x i16]* %21, i64 0, i64 %22
  %24 = load i16, i16* %23, align 2
  %25 = zext i16 %24 to i32
  %26 = sub nsw i32 65535, %25
  %27 = sub nsw i32 -1, %26
  %28 = trunc i32 %27 to i16
  %29 = sext i16 %28 to i32
  br label %30

30:                                               ; preds = %20, %14
  %31 = phi i32 [ %19, %14 ], [ %29, %20 ]
  %32 = trunc i32 %31 to i16
  %33 = getelementptr inbounds %struct.vint16m4_t, %struct.vint16m4_t* %0, i32 0, i32 0
  %34 = load i64, i64* %3, align 8
  %35 = getelementptr inbounds [32 x i16], [32 x i16]* %33, i64 0, i64 %34
  store i16 %32, i16* %35, align 2
  br label %36

36:                                               ; preds = %30
  %37 = load i64, i64* %3, align 8
  %38 = add i64 %37, 1
  store i64 %38, i64* %3, align 8
  br label %4, !llvm.loop !28

39:                                               ; preds = %4
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @test_neon(i64 noundef %0, i8* noundef %1, float* noundef %2, %struct.xnn_qu8_f32_cvt_params* noalias noundef %3) #2 {
  %5 = alloca i64, align 8
  %6 = alloca i8*, align 8
  %7 = alloca float*, align 8
  %8 = alloca %struct.xnn_qu8_f32_cvt_params*, align 8
  %9 = alloca %struct.int16x8_t, align 2
  %10 = alloca %struct.float32x4_t, align 4
  %11 = alloca %struct.uint8x8_t, align 1
  %12 = alloca %struct.int16x8_t, align 2
  %13 = alloca %struct.uint16x8_t, align 2
  %14 = alloca %struct.uint16x8_t, align 2
  %15 = alloca %struct.int32x4_t, align 4
  %16 = alloca %struct.int16x4_t, align 2
  %17 = alloca %struct.int32x4_t, align 4
  %18 = alloca %struct.int16x4_t, align 2
  %19 = alloca %struct.float32x4_t, align 4
  %20 = alloca %struct.float32x4_t, align 4
  %21 = alloca %struct.float32x4_t, align 4
  %22 = alloca %struct.float32x4_t, align 4
  %23 = alloca %struct.uint8x8_t, align 1
  %24 = alloca %struct.int16x8_t, align 2
  %25 = alloca %struct.uint16x8_t, align 2
  %26 = alloca %struct.uint16x8_t, align 2
  %27 = alloca %struct.int32x4_t, align 4
  %28 = alloca %struct.int16x4_t, align 2
  %29 = alloca %struct.int32x4_t, align 4
  %30 = alloca %struct.int16x4_t, align 2
  %31 = alloca %struct.float32x4_t, align 4
  %32 = alloca %struct.float32x4_t, align 4
  %33 = alloca %struct.float32x4_t, align 4
  %34 = alloca %struct.float32x4_t, align 4
  %35 = alloca %struct.float32x2_t, align 4
  %36 = alloca %struct.float32x2_t, align 4
  store i64 %0, i64* %5, align 8
  store i8* %1, i8** %6, align 8
  store float* %2, float** %7, align 8
  store %struct.xnn_qu8_f32_cvt_params* %3, %struct.xnn_qu8_f32_cvt_params** %8, align 8
  %37 = load i64, i64* %5, align 8
  %38 = icmp ne i64 %37, 0
  br i1 %38, label %39, label %40

39:                                               ; preds = %4
  br label %42

40:                                               ; preds = %4
  call void @__assert_fail(i8* noundef getelementptr inbounds ([11 x i8], [11 x i8]* @.str, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 16, i8* noundef getelementptr inbounds ([96 x i8], [96 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

41:                                               ; No predecessors!
  br label %42

42:                                               ; preds = %41, %39
  %43 = load i64, i64* %5, align 8
  %44 = urem i64 %43, 1
  %45 = icmp eq i64 %44, 0
  br i1 %45, label %46, label %47

46:                                               ; preds = %42
  br label %49

47:                                               ; preds = %42
  call void @__assert_fail(i8* noundef getelementptr inbounds ([29 x i8], [29 x i8]* @.str.2, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 17, i8* noundef getelementptr inbounds ([96 x i8], [96 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

48:                                               ; No predecessors!
  br label %49

49:                                               ; preds = %48, %46
  %50 = load i8*, i8** %6, align 8
  %51 = icmp ne i8* %50, null
  br i1 %51, label %52, label %53

52:                                               ; preds = %49
  br label %55

53:                                               ; preds = %49
  call void @__assert_fail(i8* noundef getelementptr inbounds ([14 x i8], [14 x i8]* @.str.3, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 18, i8* noundef getelementptr inbounds ([96 x i8], [96 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

54:                                               ; No predecessors!
  br label %55

55:                                               ; preds = %54, %52
  %56 = load float*, float** %7, align 8
  %57 = icmp ne float* %56, null
  br i1 %57, label %58, label %59

58:                                               ; preds = %55
  br label %61

59:                                               ; preds = %55
  call void @__assert_fail(i8* noundef getelementptr inbounds ([15 x i8], [15 x i8]* @.str.4, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 19, i8* noundef getelementptr inbounds ([96 x i8], [96 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

60:                                               ; No predecessors!
  br label %61

61:                                               ; preds = %60, %58
  %62 = load %struct.xnn_qu8_f32_cvt_params*, %struct.xnn_qu8_f32_cvt_params** %8, align 8
  %63 = getelementptr inbounds %struct.xnn_qu8_f32_cvt_params, %struct.xnn_qu8_f32_cvt_params* %62, i32 0, i32 0
  %64 = getelementptr inbounds %struct.anon, %struct.anon* %63, i32 0, i32 0
  %65 = load i32, i32* %64, align 4
  %66 = sub nsw i32 0, %65
  %67 = trunc i32 %66 to i16
  %68 = call { i64, i64 } @vdupq_n_s16(i16 noundef signext %67)
  %69 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %9, i32 0, i32 0
  %70 = bitcast [8 x i16]* %69 to { i64, i64 }*
  %71 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %70, i32 0, i32 0
  %72 = extractvalue { i64, i64 } %68, 0
  store i64 %72, i64* %71, align 2
  %73 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %70, i32 0, i32 1
  %74 = extractvalue { i64, i64 } %68, 1
  store i64 %74, i64* %73, align 2
  %75 = load %struct.xnn_qu8_f32_cvt_params*, %struct.xnn_qu8_f32_cvt_params** %8, align 8
  %76 = getelementptr inbounds %struct.xnn_qu8_f32_cvt_params, %struct.xnn_qu8_f32_cvt_params* %75, i32 0, i32 0
  %77 = getelementptr inbounds %struct.anon, %struct.anon* %76, i32 0, i32 1
  %78 = load float, float* %77, align 4
  %79 = call { <2 x float>, <2 x float> } @vdupq_n_f32(float noundef %78)
  %80 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %10, i32 0, i32 0
  %81 = bitcast [4 x float]* %80 to { <2 x float>, <2 x float> }*
  %82 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %81, i32 0, i32 0
  %83 = extractvalue { <2 x float>, <2 x float> } %79, 0
  store <2 x float> %83, <2 x float>* %82, align 4
  %84 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %81, i32 0, i32 1
  %85 = extractvalue { <2 x float>, <2 x float> } %79, 1
  store <2 x float> %85, <2 x float>* %84, align 4
  br label %86

86:                                               ; preds = %249, %61
  %87 = load i64, i64* %5, align 8
  %88 = icmp uge i64 %87, 8
  br i1 %88, label %89, label %252

89:                                               ; preds = %86
  %90 = load i8*, i8** %6, align 8
  %91 = call i64 @vld1_u8(i8* noundef %90)
  %92 = getelementptr inbounds %struct.uint8x8_t, %struct.uint8x8_t* %11, i32 0, i32 0
  %93 = bitcast [8 x i8]* %92 to i64*
  store i64 %91, i64* %93, align 1
  %94 = load i8*, i8** %6, align 8
  %95 = getelementptr inbounds i8, i8* %94, i64 8
  store i8* %95, i8** %6, align 8
  %96 = bitcast %struct.int16x8_t* %9 to { i64, i64 }*
  %97 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %96, i32 0, i32 0
  %98 = load i64, i64* %97, align 2
  %99 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %96, i32 0, i32 1
  %100 = load i64, i64* %99, align 2
  %101 = call { i64, i64 } @vreinterpretq_u16_s16(i64 %98, i64 %100)
  %102 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %14, i32 0, i32 0
  %103 = bitcast [8 x i16]* %102 to { i64, i64 }*
  %104 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %103, i32 0, i32 0
  %105 = extractvalue { i64, i64 } %101, 0
  store i64 %105, i64* %104, align 2
  %106 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %103, i32 0, i32 1
  %107 = extractvalue { i64, i64 } %101, 1
  store i64 %107, i64* %106, align 2
  %108 = bitcast %struct.uint16x8_t* %14 to { i64, i64 }*
  %109 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %108, i32 0, i32 0
  %110 = load i64, i64* %109, align 2
  %111 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %108, i32 0, i32 1
  %112 = load i64, i64* %111, align 2
  %113 = getelementptr inbounds %struct.uint8x8_t, %struct.uint8x8_t* %11, i32 0, i32 0
  %114 = bitcast [8 x i8]* %113 to i64*
  %115 = load i64, i64* %114, align 1
  %116 = call { i64, i64 } @vaddw_u8(i64 %110, i64 %112, i64 %115)
  %117 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %13, i32 0, i32 0
  %118 = bitcast [8 x i16]* %117 to { i64, i64 }*
  %119 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %118, i32 0, i32 0
  %120 = extractvalue { i64, i64 } %116, 0
  store i64 %120, i64* %119, align 2
  %121 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %118, i32 0, i32 1
  %122 = extractvalue { i64, i64 } %116, 1
  store i64 %122, i64* %121, align 2
  %123 = bitcast %struct.uint16x8_t* %13 to { i64, i64 }*
  %124 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %123, i32 0, i32 0
  %125 = load i64, i64* %124, align 2
  %126 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %123, i32 0, i32 1
  %127 = load i64, i64* %126, align 2
  %128 = call { i64, i64 } @vreinterpretq_s16_u16(i64 %125, i64 %127)
  %129 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %12, i32 0, i32 0
  %130 = bitcast [8 x i16]* %129 to { i64, i64 }*
  %131 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %130, i32 0, i32 0
  %132 = extractvalue { i64, i64 } %128, 0
  store i64 %132, i64* %131, align 2
  %133 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %130, i32 0, i32 1
  %134 = extractvalue { i64, i64 } %128, 1
  store i64 %134, i64* %133, align 2
  %135 = bitcast %struct.int16x8_t* %12 to { i64, i64 }*
  %136 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %135, i32 0, i32 0
  %137 = load i64, i64* %136, align 2
  %138 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %135, i32 0, i32 1
  %139 = load i64, i64* %138, align 2
  %140 = call i64 @vget_low_s16(i64 %137, i64 %139)
  %141 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %16, i32 0, i32 0
  %142 = bitcast [4 x i16]* %141 to i64*
  store i64 %140, i64* %142, align 2
  %143 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %16, i32 0, i32 0
  %144 = bitcast [4 x i16]* %143 to i64*
  %145 = load i64, i64* %144, align 2
  %146 = call { i64, i64 } @vmovl_s16(i64 %145)
  %147 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %15, i32 0, i32 0
  %148 = bitcast [4 x i32]* %147 to { i64, i64 }*
  %149 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %148, i32 0, i32 0
  %150 = extractvalue { i64, i64 } %146, 0
  store i64 %150, i64* %149, align 4
  %151 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %148, i32 0, i32 1
  %152 = extractvalue { i64, i64 } %146, 1
  store i64 %152, i64* %151, align 4
  %153 = bitcast %struct.int16x8_t* %12 to { i64, i64 }*
  %154 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %153, i32 0, i32 0
  %155 = load i64, i64* %154, align 2
  %156 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %153, i32 0, i32 1
  %157 = load i64, i64* %156, align 2
  %158 = call i64 @vget_high_s16(i64 %155, i64 %157)
  %159 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %18, i32 0, i32 0
  %160 = bitcast [4 x i16]* %159 to i64*
  store i64 %158, i64* %160, align 2
  %161 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %18, i32 0, i32 0
  %162 = bitcast [4 x i16]* %161 to i64*
  %163 = load i64, i64* %162, align 2
  %164 = call { i64, i64 } @vmovl_s16(i64 %163)
  %165 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %17, i32 0, i32 0
  %166 = bitcast [4 x i32]* %165 to { i64, i64 }*
  %167 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %166, i32 0, i32 0
  %168 = extractvalue { i64, i64 } %164, 0
  store i64 %168, i64* %167, align 4
  %169 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %166, i32 0, i32 1
  %170 = extractvalue { i64, i64 } %164, 1
  store i64 %170, i64* %169, align 4
  %171 = bitcast %struct.int32x4_t* %15 to { i64, i64 }*
  %172 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %171, i32 0, i32 0
  %173 = load i64, i64* %172, align 4
  %174 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %171, i32 0, i32 1
  %175 = load i64, i64* %174, align 4
  %176 = call { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %173, i64 %175)
  %177 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %19, i32 0, i32 0
  %178 = bitcast [4 x float]* %177 to { <2 x float>, <2 x float> }*
  %179 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %178, i32 0, i32 0
  %180 = extractvalue { <2 x float>, <2 x float> } %176, 0
  store <2 x float> %180, <2 x float>* %179, align 4
  %181 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %178, i32 0, i32 1
  %182 = extractvalue { <2 x float>, <2 x float> } %176, 1
  store <2 x float> %182, <2 x float>* %181, align 4
  %183 = bitcast %struct.int32x4_t* %17 to { i64, i64 }*
  %184 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %183, i32 0, i32 0
  %185 = load i64, i64* %184, align 4
  %186 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %183, i32 0, i32 1
  %187 = load i64, i64* %186, align 4
  %188 = call { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %185, i64 %187)
  %189 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %20, i32 0, i32 0
  %190 = bitcast [4 x float]* %189 to { <2 x float>, <2 x float> }*
  %191 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %190, i32 0, i32 0
  %192 = extractvalue { <2 x float>, <2 x float> } %188, 0
  store <2 x float> %192, <2 x float>* %191, align 4
  %193 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %190, i32 0, i32 1
  %194 = extractvalue { <2 x float>, <2 x float> } %188, 1
  store <2 x float> %194, <2 x float>* %193, align 4
  %195 = bitcast %struct.float32x4_t* %19 to { <2 x float>, <2 x float> }*
  %196 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %195, i32 0, i32 0
  %197 = load <2 x float>, <2 x float>* %196, align 4
  %198 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %195, i32 0, i32 1
  %199 = load <2 x float>, <2 x float>* %198, align 4
  %200 = bitcast %struct.float32x4_t* %10 to { <2 x float>, <2 x float> }*
  %201 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %200, i32 0, i32 0
  %202 = load <2 x float>, <2 x float>* %201, align 4
  %203 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %200, i32 0, i32 1
  %204 = load <2 x float>, <2 x float>* %203, align 4
  %205 = call { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %197, <2 x float> %199, <2 x float> %202, <2 x float> %204)
  %206 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %21, i32 0, i32 0
  %207 = bitcast [4 x float]* %206 to { <2 x float>, <2 x float> }*
  %208 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %207, i32 0, i32 0
  %209 = extractvalue { <2 x float>, <2 x float> } %205, 0
  store <2 x float> %209, <2 x float>* %208, align 4
  %210 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %207, i32 0, i32 1
  %211 = extractvalue { <2 x float>, <2 x float> } %205, 1
  store <2 x float> %211, <2 x float>* %210, align 4
  %212 = bitcast %struct.float32x4_t* %19 to i8*
  %213 = bitcast %struct.float32x4_t* %21 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %212, i8* align 4 %213, i64 16, i1 false)
  %214 = bitcast %struct.float32x4_t* %20 to { <2 x float>, <2 x float> }*
  %215 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %214, i32 0, i32 0
  %216 = load <2 x float>, <2 x float>* %215, align 4
  %217 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %214, i32 0, i32 1
  %218 = load <2 x float>, <2 x float>* %217, align 4
  %219 = bitcast %struct.float32x4_t* %10 to { <2 x float>, <2 x float> }*
  %220 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %219, i32 0, i32 0
  %221 = load <2 x float>, <2 x float>* %220, align 4
  %222 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %219, i32 0, i32 1
  %223 = load <2 x float>, <2 x float>* %222, align 4
  %224 = call { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %216, <2 x float> %218, <2 x float> %221, <2 x float> %223)
  %225 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %22, i32 0, i32 0
  %226 = bitcast [4 x float]* %225 to { <2 x float>, <2 x float> }*
  %227 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %226, i32 0, i32 0
  %228 = extractvalue { <2 x float>, <2 x float> } %224, 0
  store <2 x float> %228, <2 x float>* %227, align 4
  %229 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %226, i32 0, i32 1
  %230 = extractvalue { <2 x float>, <2 x float> } %224, 1
  store <2 x float> %230, <2 x float>* %229, align 4
  %231 = bitcast %struct.float32x4_t* %20 to i8*
  %232 = bitcast %struct.float32x4_t* %22 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %231, i8* align 4 %232, i64 16, i1 false)
  %233 = load float*, float** %7, align 8
  %234 = bitcast %struct.float32x4_t* %19 to { <2 x float>, <2 x float> }*
  %235 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %234, i32 0, i32 0
  %236 = load <2 x float>, <2 x float>* %235, align 4
  %237 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %234, i32 0, i32 1
  %238 = load <2 x float>, <2 x float>* %237, align 4
  call void @vst1q_f32(float* noundef %233, <2 x float> %236, <2 x float> %238)
  %239 = load float*, float** %7, align 8
  %240 = getelementptr inbounds float, float* %239, i64 4
  store float* %240, float** %7, align 8
  %241 = load float*, float** %7, align 8
  %242 = bitcast %struct.float32x4_t* %20 to { <2 x float>, <2 x float> }*
  %243 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %242, i32 0, i32 0
  %244 = load <2 x float>, <2 x float>* %243, align 4
  %245 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %242, i32 0, i32 1
  %246 = load <2 x float>, <2 x float>* %245, align 4
  call void @vst1q_f32(float* noundef %241, <2 x float> %244, <2 x float> %246)
  %247 = load float*, float** %7, align 8
  %248 = getelementptr inbounds float, float* %247, i64 4
  store float* %248, float** %7, align 8
  br label %249

249:                                              ; preds = %89
  %250 = load i64, i64* %5, align 8
  %251 = sub i64 %250, 8
  store i64 %251, i64* %5, align 8
  br label %86, !llvm.loop !29

252:                                              ; preds = %86
  %253 = load i64, i64* %5, align 8
  %254 = icmp ne i64 %253, 0
  br i1 %254, label %255, label %462

255:                                              ; preds = %252
  %256 = load i64, i64* %5, align 8
  %257 = icmp uge i64 %256, 1
  br i1 %257, label %258, label %259

258:                                              ; preds = %255
  br label %261

259:                                              ; preds = %255
  call void @__assert_fail(i8* noundef getelementptr inbounds ([29 x i8], [29 x i8]* @.str.5, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 41, i8* noundef getelementptr inbounds ([96 x i8], [96 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

260:                                              ; No predecessors!
  br label %261

261:                                              ; preds = %260, %258
  %262 = load i64, i64* %5, align 8
  %263 = icmp ule i64 %262, 7
  br i1 %263, label %264, label %265

264:                                              ; preds = %261
  br label %267

265:                                              ; preds = %261
  call void @__assert_fail(i8* noundef getelementptr inbounds ([29 x i8], [29 x i8]* @.str.6, i64 0, i64 0), i8* noundef getelementptr inbounds ([9 x i8], [9 x i8]* @.str.1, i64 0, i64 0), i32 noundef 42, i8* noundef getelementptr inbounds ([96 x i8], [96 x i8]* @__PRETTY_FUNCTION__.test_neon, i64 0, i64 0)) #5
  unreachable

266:                                              ; No predecessors!
  br label %267

267:                                              ; preds = %266, %264
  %268 = load i8*, i8** %6, align 8
  %269 = call i64 @vld1_u8(i8* noundef %268)
  %270 = getelementptr inbounds %struct.uint8x8_t, %struct.uint8x8_t* %23, i32 0, i32 0
  %271 = bitcast [8 x i8]* %270 to i64*
  store i64 %269, i64* %271, align 1
  %272 = bitcast %struct.int16x8_t* %9 to { i64, i64 }*
  %273 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %272, i32 0, i32 0
  %274 = load i64, i64* %273, align 2
  %275 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %272, i32 0, i32 1
  %276 = load i64, i64* %275, align 2
  %277 = call { i64, i64 } @vreinterpretq_u16_s16(i64 %274, i64 %276)
  %278 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %26, i32 0, i32 0
  %279 = bitcast [8 x i16]* %278 to { i64, i64 }*
  %280 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %279, i32 0, i32 0
  %281 = extractvalue { i64, i64 } %277, 0
  store i64 %281, i64* %280, align 2
  %282 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %279, i32 0, i32 1
  %283 = extractvalue { i64, i64 } %277, 1
  store i64 %283, i64* %282, align 2
  %284 = bitcast %struct.uint16x8_t* %26 to { i64, i64 }*
  %285 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %284, i32 0, i32 0
  %286 = load i64, i64* %285, align 2
  %287 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %284, i32 0, i32 1
  %288 = load i64, i64* %287, align 2
  %289 = getelementptr inbounds %struct.uint8x8_t, %struct.uint8x8_t* %23, i32 0, i32 0
  %290 = bitcast [8 x i8]* %289 to i64*
  %291 = load i64, i64* %290, align 1
  %292 = call { i64, i64 } @vaddw_u8(i64 %286, i64 %288, i64 %291)
  %293 = getelementptr inbounds %struct.uint16x8_t, %struct.uint16x8_t* %25, i32 0, i32 0
  %294 = bitcast [8 x i16]* %293 to { i64, i64 }*
  %295 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %294, i32 0, i32 0
  %296 = extractvalue { i64, i64 } %292, 0
  store i64 %296, i64* %295, align 2
  %297 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %294, i32 0, i32 1
  %298 = extractvalue { i64, i64 } %292, 1
  store i64 %298, i64* %297, align 2
  %299 = bitcast %struct.uint16x8_t* %25 to { i64, i64 }*
  %300 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %299, i32 0, i32 0
  %301 = load i64, i64* %300, align 2
  %302 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %299, i32 0, i32 1
  %303 = load i64, i64* %302, align 2
  %304 = call { i64, i64 } @vreinterpretq_s16_u16(i64 %301, i64 %303)
  %305 = getelementptr inbounds %struct.int16x8_t, %struct.int16x8_t* %24, i32 0, i32 0
  %306 = bitcast [8 x i16]* %305 to { i64, i64 }*
  %307 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %306, i32 0, i32 0
  %308 = extractvalue { i64, i64 } %304, 0
  store i64 %308, i64* %307, align 2
  %309 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %306, i32 0, i32 1
  %310 = extractvalue { i64, i64 } %304, 1
  store i64 %310, i64* %309, align 2
  %311 = bitcast %struct.int16x8_t* %24 to { i64, i64 }*
  %312 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %311, i32 0, i32 0
  %313 = load i64, i64* %312, align 2
  %314 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %311, i32 0, i32 1
  %315 = load i64, i64* %314, align 2
  %316 = call i64 @vget_low_s16(i64 %313, i64 %315)
  %317 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %28, i32 0, i32 0
  %318 = bitcast [4 x i16]* %317 to i64*
  store i64 %316, i64* %318, align 2
  %319 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %28, i32 0, i32 0
  %320 = bitcast [4 x i16]* %319 to i64*
  %321 = load i64, i64* %320, align 2
  %322 = call { i64, i64 } @vmovl_s16(i64 %321)
  %323 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %27, i32 0, i32 0
  %324 = bitcast [4 x i32]* %323 to { i64, i64 }*
  %325 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %324, i32 0, i32 0
  %326 = extractvalue { i64, i64 } %322, 0
  store i64 %326, i64* %325, align 4
  %327 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %324, i32 0, i32 1
  %328 = extractvalue { i64, i64 } %322, 1
  store i64 %328, i64* %327, align 4
  %329 = bitcast %struct.int16x8_t* %24 to { i64, i64 }*
  %330 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %329, i32 0, i32 0
  %331 = load i64, i64* %330, align 2
  %332 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %329, i32 0, i32 1
  %333 = load i64, i64* %332, align 2
  %334 = call i64 @vget_high_s16(i64 %331, i64 %333)
  %335 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %30, i32 0, i32 0
  %336 = bitcast [4 x i16]* %335 to i64*
  store i64 %334, i64* %336, align 2
  %337 = getelementptr inbounds %struct.int16x4_t, %struct.int16x4_t* %30, i32 0, i32 0
  %338 = bitcast [4 x i16]* %337 to i64*
  %339 = load i64, i64* %338, align 2
  %340 = call { i64, i64 } @vmovl_s16(i64 %339)
  %341 = getelementptr inbounds %struct.int32x4_t, %struct.int32x4_t* %29, i32 0, i32 0
  %342 = bitcast [4 x i32]* %341 to { i64, i64 }*
  %343 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %342, i32 0, i32 0
  %344 = extractvalue { i64, i64 } %340, 0
  store i64 %344, i64* %343, align 4
  %345 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %342, i32 0, i32 1
  %346 = extractvalue { i64, i64 } %340, 1
  store i64 %346, i64* %345, align 4
  %347 = bitcast %struct.int32x4_t* %27 to { i64, i64 }*
  %348 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %347, i32 0, i32 0
  %349 = load i64, i64* %348, align 4
  %350 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %347, i32 0, i32 1
  %351 = load i64, i64* %350, align 4
  %352 = call { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %349, i64 %351)
  %353 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %31, i32 0, i32 0
  %354 = bitcast [4 x float]* %353 to { <2 x float>, <2 x float> }*
  %355 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %354, i32 0, i32 0
  %356 = extractvalue { <2 x float>, <2 x float> } %352, 0
  store <2 x float> %356, <2 x float>* %355, align 4
  %357 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %354, i32 0, i32 1
  %358 = extractvalue { <2 x float>, <2 x float> } %352, 1
  store <2 x float> %358, <2 x float>* %357, align 4
  %359 = bitcast %struct.float32x4_t* %31 to { <2 x float>, <2 x float> }*
  %360 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %359, i32 0, i32 0
  %361 = load <2 x float>, <2 x float>* %360, align 4
  %362 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %359, i32 0, i32 1
  %363 = load <2 x float>, <2 x float>* %362, align 4
  %364 = bitcast %struct.float32x4_t* %10 to { <2 x float>, <2 x float> }*
  %365 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %364, i32 0, i32 0
  %366 = load <2 x float>, <2 x float>* %365, align 4
  %367 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %364, i32 0, i32 1
  %368 = load <2 x float>, <2 x float>* %367, align 4
  %369 = call { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %361, <2 x float> %363, <2 x float> %366, <2 x float> %368)
  %370 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %32, i32 0, i32 0
  %371 = bitcast [4 x float]* %370 to { <2 x float>, <2 x float> }*
  %372 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %371, i32 0, i32 0
  %373 = extractvalue { <2 x float>, <2 x float> } %369, 0
  store <2 x float> %373, <2 x float>* %372, align 4
  %374 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %371, i32 0, i32 1
  %375 = extractvalue { <2 x float>, <2 x float> } %369, 1
  store <2 x float> %375, <2 x float>* %374, align 4
  %376 = bitcast %struct.float32x4_t* %31 to i8*
  %377 = bitcast %struct.float32x4_t* %32 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %376, i8* align 4 %377, i64 16, i1 false)
  %378 = load i64, i64* %5, align 8
  %379 = and i64 %378, 4
  %380 = icmp ne i64 %379, 0
  br i1 %380, label %381, label %423

381:                                              ; preds = %267
  %382 = load float*, float** %7, align 8
  %383 = bitcast %struct.float32x4_t* %31 to { <2 x float>, <2 x float> }*
  %384 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %383, i32 0, i32 0
  %385 = load <2 x float>, <2 x float>* %384, align 4
  %386 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %383, i32 0, i32 1
  %387 = load <2 x float>, <2 x float>* %386, align 4
  call void @vst1q_f32(float* noundef %382, <2 x float> %385, <2 x float> %387)
  %388 = load float*, float** %7, align 8
  %389 = getelementptr inbounds float, float* %388, i64 4
  store float* %389, float** %7, align 8
  %390 = bitcast %struct.int32x4_t* %29 to { i64, i64 }*
  %391 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %390, i32 0, i32 0
  %392 = load i64, i64* %391, align 4
  %393 = getelementptr inbounds { i64, i64 }, { i64, i64 }* %390, i32 0, i32 1
  %394 = load i64, i64* %393, align 4
  %395 = call { <2 x float>, <2 x float> } @vcvtq_f32_s32(i64 %392, i64 %394)
  %396 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %33, i32 0, i32 0
  %397 = bitcast [4 x float]* %396 to { <2 x float>, <2 x float> }*
  %398 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %397, i32 0, i32 0
  %399 = extractvalue { <2 x float>, <2 x float> } %395, 0
  store <2 x float> %399, <2 x float>* %398, align 4
  %400 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %397, i32 0, i32 1
  %401 = extractvalue { <2 x float>, <2 x float> } %395, 1
  store <2 x float> %401, <2 x float>* %400, align 4
  %402 = bitcast %struct.float32x4_t* %31 to i8*
  %403 = bitcast %struct.float32x4_t* %33 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %402, i8* align 4 %403, i64 16, i1 false)
  %404 = bitcast %struct.float32x4_t* %31 to { <2 x float>, <2 x float> }*
  %405 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %404, i32 0, i32 0
  %406 = load <2 x float>, <2 x float>* %405, align 4
  %407 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %404, i32 0, i32 1
  %408 = load <2 x float>, <2 x float>* %407, align 4
  %409 = bitcast %struct.float32x4_t* %10 to { <2 x float>, <2 x float> }*
  %410 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %409, i32 0, i32 0
  %411 = load <2 x float>, <2 x float>* %410, align 4
  %412 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %409, i32 0, i32 1
  %413 = load <2 x float>, <2 x float>* %412, align 4
  %414 = call { <2 x float>, <2 x float> } @vmulq_f32(<2 x float> %406, <2 x float> %408, <2 x float> %411, <2 x float> %413)
  %415 = getelementptr inbounds %struct.float32x4_t, %struct.float32x4_t* %34, i32 0, i32 0
  %416 = bitcast [4 x float]* %415 to { <2 x float>, <2 x float> }*
  %417 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %416, i32 0, i32 0
  %418 = extractvalue { <2 x float>, <2 x float> } %414, 0
  store <2 x float> %418, <2 x float>* %417, align 4
  %419 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %416, i32 0, i32 1
  %420 = extractvalue { <2 x float>, <2 x float> } %414, 1
  store <2 x float> %420, <2 x float>* %419, align 4
  %421 = bitcast %struct.float32x4_t* %31 to i8*
  %422 = bitcast %struct.float32x4_t* %34 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %421, i8* align 4 %422, i64 16, i1 false)
  br label %423

423:                                              ; preds = %381, %267
  %424 = bitcast %struct.float32x4_t* %31 to { <2 x float>, <2 x float> }*
  %425 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %424, i32 0, i32 0
  %426 = load <2 x float>, <2 x float>* %425, align 4
  %427 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %424, i32 0, i32 1
  %428 = load <2 x float>, <2 x float>* %427, align 4
  %429 = call <2 x float> @vget_low_f32(<2 x float> %426, <2 x float> %428)
  %430 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %35, i32 0, i32 0
  %431 = bitcast [2 x float]* %430 to <2 x float>*
  store <2 x float> %429, <2 x float>* %431, align 4
  %432 = load i64, i64* %5, align 8
  %433 = and i64 %432, 2
  %434 = icmp ne i64 %433, 0
  br i1 %434, label %435, label %452

435:                                              ; preds = %423
  %436 = load float*, float** %7, align 8
  %437 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %35, i32 0, i32 0
  %438 = bitcast [2 x float]* %437 to <2 x float>*
  %439 = load <2 x float>, <2 x float>* %438, align 4
  call void @vst1_f32(float* noundef %436, <2 x float> %439)
  %440 = load float*, float** %7, align 8
  %441 = getelementptr inbounds float, float* %440, i64 2
  store float* %441, float** %7, align 8
  %442 = bitcast %struct.float32x4_t* %31 to { <2 x float>, <2 x float> }*
  %443 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %442, i32 0, i32 0
  %444 = load <2 x float>, <2 x float>* %443, align 4
  %445 = getelementptr inbounds { <2 x float>, <2 x float> }, { <2 x float>, <2 x float> }* %442, i32 0, i32 1
  %446 = load <2 x float>, <2 x float>* %445, align 4
  %447 = call <2 x float> @vget_high_f32(<2 x float> %444, <2 x float> %446)
  %448 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %36, i32 0, i32 0
  %449 = bitcast [2 x float]* %448 to <2 x float>*
  store <2 x float> %447, <2 x float>* %449, align 4
  %450 = bitcast %struct.float32x2_t* %35 to i8*
  %451 = bitcast %struct.float32x2_t* %36 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %450, i8* align 4 %451, i64 8, i1 false)
  br label %452

452:                                              ; preds = %435, %423
  %453 = load i64, i64* %5, align 8
  %454 = and i64 %453, 1
  %455 = icmp ne i64 %454, 0
  br i1 %455, label %456, label %461

456:                                              ; preds = %452
  %457 = load float*, float** %7, align 8
  %458 = getelementptr inbounds %struct.float32x2_t, %struct.float32x2_t* %35, i32 0, i32 0
  %459 = bitcast [2 x float]* %458 to <2 x float>*
  %460 = load <2 x float>, <2 x float>* %459, align 4
  call void @vst1_lane_f32(float* noundef %457, <2 x float> %460, i32 noundef 0)
  br label %461

461:                                              ; preds = %456, %452
  br label %462

462:                                              ; preds = %461, %252
  ret void
}

; Function Attrs: noreturn nounwind
declare void @__assert_fail(i8* noundef, i8* noundef, i32 noundef, i8* noundef) #3

; Function Attrs: argmemonly nofree nounwind willreturn
declare void @llvm.memcpy.p0i8.p0i8.i64(i8* noalias nocapture writeonly, i8* noalias nocapture readonly, i64, i1 immarg) #4

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @test_rvv(i64 noundef %0, i8* noundef %1, float* noundef %2, %struct.xnn_qu8_f32_cvt_params* noalias noundef %3) #0 {
  %5 = alloca i64, align 8
  %6 = alloca i8*, align 8
  %7 = alloca float*, align 8
  %8 = alloca %struct.xnn_qu8_f32_cvt_params*, align 8
  %9 = alloca i16, align 2
  %10 = alloca float, align 4
  %11 = alloca i64, align 8
  %12 = alloca %struct.vuint8m2_t, align 8
  %13 = alloca %struct.vuint16m4_t, align 8
  %14 = alloca %struct.vuint16m4_t, align 8
  %15 = alloca %struct.vint16m4_t, align 8
  %16 = alloca %struct.vint32m8_t, align 8
  %17 = alloca %struct.vfloat32m8_t, align 8
  %18 = alloca %struct.vfloat32m8_t, align 4
  store i64 %0, i64* %5, align 8
  store i8* %1, i8** %6, align 8
  store float* %2, float** %7, align 8
  store %struct.xnn_qu8_f32_cvt_params* %3, %struct.xnn_qu8_f32_cvt_params** %8, align 8
  %19 = load i64, i64* %5, align 8
  %20 = icmp ne i64 %19, 0
  br i1 %20, label %21, label %22

21:                                               ; preds = %4
  br label %24

22:                                               ; preds = %4
  call void @__assert_fail(i8* noundef getelementptr inbounds ([11 x i8], [11 x i8]* @.str, i64 0, i64 0), i8* noundef getelementptr inbounds ([8 x i8], [8 x i8]* @.str.7, i64 0, i64 0), i32 noundef 7, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_rvv, i64 0, i64 0)) #5
  unreachable

23:                                               ; No predecessors!
  br label %24

24:                                               ; preds = %23, %21
  %25 = load i64, i64* %5, align 8
  %26 = urem i64 %25, 1
  %27 = icmp eq i64 %26, 0
  br i1 %27, label %28, label %29

28:                                               ; preds = %24
  br label %31

29:                                               ; preds = %24
  call void @__assert_fail(i8* noundef getelementptr inbounds ([29 x i8], [29 x i8]* @.str.2, i64 0, i64 0), i8* noundef getelementptr inbounds ([8 x i8], [8 x i8]* @.str.7, i64 0, i64 0), i32 noundef 8, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_rvv, i64 0, i64 0)) #5
  unreachable

30:                                               ; No predecessors!
  br label %31

31:                                               ; preds = %30, %28
  %32 = load i8*, i8** %6, align 8
  %33 = icmp ne i8* %32, null
  br i1 %33, label %34, label %35

34:                                               ; preds = %31
  br label %37

35:                                               ; preds = %31
  call void @__assert_fail(i8* noundef getelementptr inbounds ([14 x i8], [14 x i8]* @.str.3, i64 0, i64 0), i8* noundef getelementptr inbounds ([8 x i8], [8 x i8]* @.str.7, i64 0, i64 0), i32 noundef 9, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_rvv, i64 0, i64 0)) #5
  unreachable

36:                                               ; No predecessors!
  br label %37

37:                                               ; preds = %36, %34
  %38 = load float*, float** %7, align 8
  %39 = icmp ne float* %38, null
  br i1 %39, label %40, label %41

40:                                               ; preds = %37
  br label %43

41:                                               ; preds = %37
  call void @__assert_fail(i8* noundef getelementptr inbounds ([15 x i8], [15 x i8]* @.str.4, i64 0, i64 0), i8* noundef getelementptr inbounds ([8 x i8], [8 x i8]* @.str.7, i64 0, i64 0), i32 noundef 10, i8* noundef getelementptr inbounds ([95 x i8], [95 x i8]* @__PRETTY_FUNCTION__.test_rvv, i64 0, i64 0)) #5
  unreachable

42:                                               ; No predecessors!
  br label %43

43:                                               ; preds = %42, %40
  %44 = load %struct.xnn_qu8_f32_cvt_params*, %struct.xnn_qu8_f32_cvt_params** %8, align 8
  %45 = getelementptr inbounds %struct.xnn_qu8_f32_cvt_params, %struct.xnn_qu8_f32_cvt_params* %44, i32 0, i32 0
  %46 = getelementptr inbounds %struct.anon, %struct.anon* %45, i32 0, i32 0
  %47 = load i32, i32* %46, align 4
  %48 = sub i32 0, %47
  %49 = trunc i32 %48 to i16
  store i16 %49, i16* %9, align 2
  %50 = load %struct.xnn_qu8_f32_cvt_params*, %struct.xnn_qu8_f32_cvt_params** %8, align 8
  %51 = getelementptr inbounds %struct.xnn_qu8_f32_cvt_params, %struct.xnn_qu8_f32_cvt_params* %50, i32 0, i32 0
  %52 = getelementptr inbounds %struct.anon, %struct.anon* %51, i32 0, i32 1
  %53 = load float, float* %52, align 4
  store float %53, float* %10, align 4
  br label %54

54:                                               ; preds = %73, %43
  %55 = load i64, i64* %5, align 8
  %56 = icmp ugt i64 %55, 0
  br i1 %56, label %57, label %83

57:                                               ; preds = %54
  %58 = load i64, i64* %5, align 8
  %59 = call i64 @__riscv_vsetvl_e8m2(i64 noundef %58)
  store i64 %59, i64* %11, align 8
  %60 = load i8*, i8** %6, align 8
  %61 = load i64, i64* %11, align 8
  call void @__riscv_vle8_v_u8m2(%struct.vuint8m2_t* sret(%struct.vuint8m2_t) align 1 %12, i8* noundef %60, i64 noundef %61)
  %62 = load i64, i64* %11, align 8
  call void @__riscv_vzext_vf2_u16m4(%struct.vuint16m4_t* sret(%struct.vuint16m4_t) align 2 %13, %struct.vuint8m2_t* noundef byval(%struct.vuint8m2_t) align 8 %12, i64 noundef %62)
  %63 = load i16, i16* %9, align 2
  %64 = load i64, i64* %11, align 8
  call void @__riscv_vadd_vx_u16m4(%struct.vuint16m4_t* sret(%struct.vuint16m4_t) align 2 %14, %struct.vuint16m4_t* noundef byval(%struct.vuint16m4_t) align 8 %13, i16 noundef zeroext %63, i64 noundef %64)
  call void @__riscv_vreinterpret_v_u16m4_i16m4(%struct.vint16m4_t* sret(%struct.vint16m4_t) align 2 %15, %struct.vuint16m4_t* noundef byval(%struct.vuint16m4_t) align 8 %14)
  %65 = load i64, i64* %11, align 8
  call void @__riscv_vsext_vf2_i32m8(%struct.vint32m8_t* sret(%struct.vint32m8_t) align 4 %16, %struct.vint16m4_t* noundef byval(%struct.vint16m4_t) align 8 %15, i64 noundef %65)
  %66 = load i64, i64* %11, align 8
  call void @__riscv_vfcvt_f_x_v_f32m8(%struct.vfloat32m8_t* sret(%struct.vfloat32m8_t) align 4 %17, %struct.vint32m8_t* noundef byval(%struct.vint32m8_t) align 8 %16, i64 noundef %66)
  %67 = load float, float* %10, align 4
  %68 = load i64, i64* %11, align 8
  call void @__riscv_vfmul_vf_f32m8(%struct.vfloat32m8_t* sret(%struct.vfloat32m8_t) align 4 %18, %struct.vfloat32m8_t* noundef byval(%struct.vfloat32m8_t) align 8 %17, float noundef %67, i64 noundef %68)
  %69 = bitcast %struct.vfloat32m8_t* %17 to i8*
  %70 = bitcast %struct.vfloat32m8_t* %18 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* align 4 %69, i8* align 4 %70, i64 128, i1 false)
  %71 = load float*, float** %7, align 8
  %72 = load i64, i64* %11, align 8
  call void @__riscv_vse32_v_f32m8(float* noundef %71, %struct.vfloat32m8_t* noundef byval(%struct.vfloat32m8_t) align 8 %17, i64 noundef %72)
  br label %73

73:                                               ; preds = %57
  %74 = load i64, i64* %11, align 8
  %75 = load i64, i64* %5, align 8
  %76 = sub i64 %75, %74
  store i64 %76, i64* %5, align 8
  %77 = load i64, i64* %11, align 8
  %78 = load i8*, i8** %6, align 8
  %79 = getelementptr inbounds i8, i8* %78, i64 %77
  store i8* %79, i8** %6, align 8
  %80 = load i64, i64* %11, align 8
  %81 = load float*, float** %7, align 8
  %82 = getelementptr inbounds float, float* %81, i64 %80
  store float* %82, float** %7, align 8
  br label %54, !llvm.loop !30

83:                                               ; preds = %54
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @equivalent(i64 noundef %0, i8* noundef %1, float* noundef %2, float* noundef %3, %struct.xnn_qu8_f32_cvt_params* noundef %4) #0 {
  %6 = alloca i32, align 4
  %7 = alloca i64, align 8
  %8 = alloca i8*, align 8
  %9 = alloca float*, align 8
  %10 = alloca float*, align 8
  %11 = alloca %struct.xnn_qu8_f32_cvt_params*, align 8
  %12 = alloca i64, align 8
  store i64 %0, i64* %7, align 8
  store i8* %1, i8** %8, align 8
  store float* %2, float** %9, align 8
  store float* %3, float** %10, align 8
  store %struct.xnn_qu8_f32_cvt_params* %4, %struct.xnn_qu8_f32_cvt_params** %11, align 8
  %13 = load i64, i64* %7, align 8
  %14 = load i8*, i8** %8, align 8
  %15 = load float*, float** %9, align 8
  %16 = load %struct.xnn_qu8_f32_cvt_params*, %struct.xnn_qu8_f32_cvt_params** %11, align 8
  call void @test_neon(i64 noundef %13, i8* noundef %14, float* noundef %15, %struct.xnn_qu8_f32_cvt_params* noundef %16)
  %17 = load i64, i64* %7, align 8
  %18 = load i8*, i8** %8, align 8
  %19 = load float*, float** %10, align 8
  %20 = load %struct.xnn_qu8_f32_cvt_params*, %struct.xnn_qu8_f32_cvt_params** %11, align 8
  call void @test_rvv(i64 noundef %17, i8* noundef %18, float* noundef %19, %struct.xnn_qu8_f32_cvt_params* noundef %20)
  store i64 0, i64* %12, align 8
  br label %21

21:                                               ; preds = %57, %5
  %22 = load i64, i64* %12, align 8
  %23 = load i64, i64* %7, align 8
  %24 = icmp ult i64 %22, %23
  br i1 %24, label %25, label %60

25:                                               ; preds = %21
  %26 = load float*, float** %9, align 8
  %27 = load i64, i64* %12, align 8
  %28 = getelementptr inbounds float, float* %26, i64 %27
  %29 = load float, float* %28, align 4
  %30 = load float*, float** %10, align 8
  %31 = load i64, i64* %12, align 8
  %32 = getelementptr inbounds float, float* %30, i64 %31
  %33 = load float, float* %32, align 4
  %34 = fcmp oeq float %29, %33
  br i1 %34, label %56, label %35

35:                                               ; preds = %25
  %36 = load float*, float** %9, align 8
  %37 = load i64, i64* %12, align 8
  %38 = getelementptr inbounds float, float* %36, i64 %37
  %39 = load float, float* %38, align 4
  %40 = load float*, float** %9, align 8
  %41 = load i64, i64* %12, align 8
  %42 = getelementptr inbounds float, float* %40, i64 %41
  %43 = load float, float* %42, align 4
  %44 = fcmp une float %39, %43
  br i1 %44, label %45, label %55

45:                                               ; preds = %35
  %46 = load float*, float** %10, align 8
  %47 = load i64, i64* %12, align 8
  %48 = getelementptr inbounds float, float* %46, i64 %47
  %49 = load float, float* %48, align 4
  %50 = load float*, float** %10, align 8
  %51 = load i64, i64* %12, align 8
  %52 = getelementptr inbounds float, float* %50, i64 %51
  %53 = load float, float* %52, align 4
  %54 = fcmp une float %49, %53
  br i1 %54, label %56, label %55

55:                                               ; preds = %45, %35
  store i32 0, i32* %6, align 4
  br label %61

56:                                               ; preds = %45, %25
  br label %57

57:                                               ; preds = %56
  %58 = load i64, i64* %12, align 8
  %59 = add i64 %58, 1
  store i64 %59, i64* %12, align 8
  br label %21, !llvm.loop !31

60:                                               ; preds = %21
  store i32 1, i32* %6, align 4
  br label %61

61:                                               ; preds = %60, %55
  %62 = load i32, i32* %6, align 4
  ret i32 %62
}

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { argmemonly nofree nounwind willreturn writeonly }
attributes #2 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="64" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { argmemonly nofree nounwind willreturn }
attributes #5 = { noreturn nounwind }

!llvm.module.flags = !{!0, !1, !2, !3, !4}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 7, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 1}
!4 = !{i32 7, !"frame-pointer", i32 2}
!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
!7 = distinct !{!7, !6}
!8 = distinct !{!8, !6}
!9 = distinct !{!9, !6}
!10 = distinct !{!10, !6}
!11 = distinct !{!11, !6}
!12 = distinct !{!12, !6}
!13 = distinct !{!13, !6}
!14 = distinct !{!14, !6}
!15 = distinct !{!15, !6}
!16 = distinct !{!16, !6}
!17 = distinct !{!17, !6}
!18 = distinct !{!18, !6}
!19 = distinct !{!19, !6}
!20 = distinct !{!20, !6}
!21 = distinct !{!21, !6}
!22 = distinct !{!22, !6}
!23 = distinct !{!23, !6}
!24 = distinct !{!24, !6}
!25 = distinct !{!25, !6}
!26 = distinct !{!26, !6}
!27 = distinct !{!27, !6}
!28 = distinct !{!28, !6}
!29 = distinct !{!29, !6}
!30 = distinct !{!30, !6}
!31 = distinct !{!31, !6}
