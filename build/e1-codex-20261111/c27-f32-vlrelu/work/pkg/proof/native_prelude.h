/* Native parser declarations; the parameter layout is the frozen XNNPACK scalar layout. */
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
struct xnn_f32_lrelu_params { struct { float slope; } scalar; };
